#pragma once
#include "sweep.hpp"

using Key = vector<ll>;

// A rectilinear set on a Cartesian grid. x runs fastest. A cell is
// either completely present or completely absent, with half-open sides.
struct Region {
    array<vector<ll>,3> w;
    array<int,3> n{}, stride{};
    vector<unsigned char> a;

    int size() const { return int(a.size()); }
    int index(int t, int d) const { return (t / stride[d]) % n[d]; }
    ll length(int d) const { return accumulate(w[d].begin(),w[d].end(),0LL); }

    int dimensions() {
        int count = 1;
        for (int d = 0; d < 3; ++d) {
            if (w[d].empty() || w[d].size() > 2*MAX_TILES+2)
                throw overflow_error("number of grid segments");
            n[d] = int(w[d].size());
            stride[d] = count;
            count *= n[d];
        }
        return count;
    }
    bool cube() const {
        return size() == 1 && a[0] && w[0][0] == w[1][0] && w[1][0] == w[2][0];
    }
    int corners() const {
        int c = 0;
        for (int m = 0; m < 8; ++m) {
            int t = 0;
            for (int d = 0; d < 3; ++d)
                if ((m >> d) & 1) t += (n[d]-1)*stride[d];
            c += a[t];
        }
        return c;
    }

    // Keep exactly the grid planes at which a row of cells changes
    // occupancy. This also removes empty margins. Work on a nonempty set.
    void compress() {
        array<vector<int>,3> first;
        array<vector<ll>,3> next;
        ll g = 0;
        for (int d = 0; d < 3; ++d) {
            vector<int> mark(n[d]+1,0);
            for (int t = 0; t < size(); ++t) if (a[t]) {
                int u = index(t,d);
                if (!u || !a[t-stride[d]]) mark[u] = 1;
                if (u+1 == n[d] || !a[t+stride[d]]) mark[u+1] = 1;
            }
            int start = -1;
            for (int j = 0; j <= n[d]; ++j) if (mark[j]) {
                if (start >= 0) {
                    ll width = accumulate(w[d].begin()+start,w[d].begin()+j,0LL);
                    first[d].push_back(start);
                    next[d].push_back(width);
                    g = gcd(g,width);
                }
                start = j;
            }
            if (first[d].empty()) throw logic_error("empty compression");
        }
        vector<unsigned char> cells;
        for (int z : first[2])
        for (int y : first[1])
        for (int x : first[0])
            cells.push_back(a[x+y*stride[1]+z*stride[2]]);
        for (auto& v : next)
            for (ll& x : v) x /= g;
        w = move(next);
        a = move(cells);
        if (dimensions() != size()) throw logic_error("compression dimensions");
    }

    vector<Region> split() const {
        vector<Region> result;
        vector<unsigned char> left = a;
        for (int i = 0; i < size(); ++i) if (left[i]) {
            Region c = *this;
            fill(c.a.begin(),c.a.end(),0);
            vector<int> stack{i};
            left[i] = 0;
            while (!stack.empty()) {
                int t = stack.back();
                stack.pop_back();
                c.a[t] = 1;
                for (int d = 0; d < 3; ++d) {
                    for (int dir : {-1,1}) {
                        int j = index(t,d)+dir;
                        if (j < 0 || j >= n[d]) continue;
                        int u = t+dir*stride[d];
                        if (left[u]) {
                            left[u] = 0;
                            stack.push_back(u);
                        }
                    }
                }
            }
            c.compress();
            result.push_back(move(c));
        }
        return result;
    }

    // The prefix determines the number of widths and the exact number of
    // packed bits. No hash equality is used for identifying two regions.
    Key key() const {
        array<int,3> p{0,1,2};
        Key best;
        do {
            for (int mask = 0; mask < 8; ++mask) {
                Key k{n[p[0]],n[p[1]],n[p[2]]};
                int step[3], base = 0;
                for (int j = 0; j < 3; ++j) {
                    int d = p[j];
                    bool rev = (mask >> j) & 1;
                    step[j] = rev ? -stride[d] : stride[d];
                    if (rev) base += (n[d]-1)*stride[d];
                    for (int i = 0; i < n[d]; ++i)
                        k.push_back(w[d][rev ? n[d]-1-i : i]);
                }
                if (!best.empty() && lexicographical_compare(
                        best.begin(),best.begin()+k.size(),k.begin(),k.end())) continue;
                int used = 0;
                ll word = 0;
                for (int z = 0; z < n[p[2]]; ++z)
                for (int y = 0; y < n[p[1]]; ++y)
                for (int x = 0; x < n[p[0]]; ++x) {
                    word = word*2 + a[base+x*step[0]+y*step[1]+z*step[2]];
                    if (++used == 60) {
                        k.push_back(word);
                        used = 0;
                        word = 0;
                    }
                }
                if (used) k.push_back(word);
                if (best.empty() || k < best) best = move(k);
            }
        } while (next_permutation(p.begin(),p.end()));
        return best;
    }

    // For a gap in a line, greedily extend each subinterval as far as
    // its pointwise side caps allow. Starting farther right cannot reduce
    // the furthest reachable endpoint. The last interval may be short.
    int intervals(int d, int offset, int l, int r, const vector<ll>& cap) const {
        int j = l, result = 0;
        ll pos = 0, boundary = 0;
        while (j < r) {
            if (++result > MAX_TILES) return MAX_TILES+1;
            ll stop = LLONG_MAX;
            while (j < r) {
                ll candidate = pos + cap[offset+j*stride[d]];
                // At a breakpoint we may stop there, even when crossing
                // the boundary would violate the next cap.
                if (candidate <= boundary) {
                    stop = boundary;
                    break;
                }
                stop = min(stop,candidate);
                if (stop < boundary + w[d][j]) break;
                boundary += w[d][j++];
                if (stop == boundary) break;
            }
            if (stop <= pos) throw logic_error("zero reach");
            pos = stop;
        }
        return result;
    }

    // Lower bound for every cubing of the region. All positive rational
    // summands are rounded DOWN in units of 1/UNIT. The ceiling after
    // summation is safe because the number of cubes is an integer.
    int lower() const {
        ll shortest = min({length(0),length(1),length(2)});
        vector<ll> cap(size(),shortest);
        int bound = 0;
        for (int d = 0; d < 3; ++d) {
            if (length(d) > 100000000000LL) throw overflow_error("grid scale");
            int b = (d+1)%3, c = (d+2)%3;
            for (int i = 0; i < n[b]; ++i)
            for (int j = 0; j < n[c]; ++j) {
                int off = i*stride[b]+j*stride[c], t = 0;
                while (t < n[d]) {
                    if (!a[off+t*stride[d]]) { ++t; continue; }
                    int l = t;
                    ll len = 0;
                    do { len += w[d][t++]; } while (t < n[d] && a[off+t*stride[d]]);
                    for (; l < t; ++l) {
                        ll& h = cap[off+l*stride[d]];
                        h = min(h,len);
                    }
                }
            }
        }

        // Cheap first pass with the pointwise bound, then the stronger
        // bound separately in each of the three directions.
        Wide total = 0;
        for (int i = 0; i < size(); ++i) if (a[i]) {
            Wide vol = UNIT;
            for (int d = 0; d < 3; ++d) vol *= w[d][index(i,d)];
            Wide h = cap[i];
            total += vol/(h*h*h);
            if (total > MAX_TILES*UNIT) return MAX_TILES+1;
        }
        for (int d = 0; d < 3; ++d) {
            int b = (d+1)%3, c = (d+2)%3;
            Wide price = 0;
            for (int i = 0; i < n[b]; ++i)
            for (int j = 0; j < n[c]; ++j) {
                int off = i*stride[b]+j*stride[c], t = 0, pieces = 0;
                Wide area = Wide(w[b][i])*w[c][j]*UNIT;
                while (t < n[d]) {
                    if (!a[off+t*stride[d]]) { ++t; continue; }
                    int l = t;
                    ll h0 = shortest, len = 0;
                    Wide sum = 0;
                    do {
                        ll h = cap[off+t*stride[d]];
                        h0 = min(h0,h);
                        sum += area*w[d][t]/(Wide(h)*h*h);
                        len += w[d][t++];
                    } while (t < n[d] && a[off+t*stride[d]]);
                    int k = intervals(d,off,l,t,cap);
                    pieces += k;
                    if (pieces > MAX_TILES) return MAX_TILES+1;
                    Wide jensen = area*k*k*k/(Wide(len)*len);
                    if (k >= 2 && k*h0 < len) {
                        Wide part = area/(Wide(h0)*h0);
                        part += area*(k-1)*(k-1)*(k-1)/(Wide(len-h0)*(len-h0));
                        jensen = max(jensen,part);
                    }
                    price += max(sum,jensen);
                    if (price > MAX_TILES*UNIT) return MAX_TILES+1;
                }
                bound = max(bound,pieces);
            }
            bound = max(bound,int((price + UNIT-1)/UNIT));
        }
        return bound;
    }
};
