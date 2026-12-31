#pragma once
#include "region.hpp"

struct Cube {
    array<ll,3> x;
    ll s;
};

// A supporting plane has in-plane directions u,v and normal a. Near and
// far refer to the two extremes along a. Reversals act only in the plane.
struct Panel {
    int a, u, v;
    bool far, rx, ry;
    ll g, W, H, L;
    int max_spanning;
    vector<pair<ll,ll>> initial;
    vector<Rect> holes;
    Key key;

    Panel(const Region& s, int axis, bool opposite, int i, bool r, bool t)
        : a(axis), u(i), v(3-axis-i), far(opposite), rx(r), ry(t) {
        W = s.length(u);
        H = s.length(v);
        L = min({W,H,s.length(a)});
        int offset = far ? (s.n[a]-1)*s.stride[a] : 0;
        Wide area = 0;
        ll x = 0;
        for (int j = 0; j < s.n[u]; ++j) {
            int i0 = rx ? s.n[u]-1-j : j;
            ll width = s.w[u][i0];
            auto present = [&](int k) {
                int i1 = ry ? s.n[v]-1-k : k;
                return bool(s.a[offset+i0*s.stride[u]+i1*s.stride[v]]);
            };
            auto height = [&](int k) { return s.w[v][ry ? s.n[v]-1-k : k]; };
            // First take the entire empty base of this column.
            ll y = 0;
            int k = 0;
            while (k < s.n[v] && !present(k)) y += height(k++);
            if (initial.empty() || initial.back().second != y)
                initial.emplace_back(x,y);
            while (k < s.n[v]) {
                if (present(k)) {
                    ll h = height(k++);
                    area += Wide(width)*h;
                    y += h;
                    continue;
                }
                // Make every higher gap a prescribed rectangle, joining
                // horizontally adjacent ones with the same vertical span.
                ll low = y;
                do { y += height(k++); } while (k < s.n[v] && !present(k));
                auto match = find_if(holes.begin(),holes.end(),[&](Rect q) {
                    return q.X == x && q.y == low && q.Y == y;
                });
                if (match == holes.end()) holes.push_back({x,low,x+width,y});
                else match->X += width;
            }
            assert(y == H);
            x += width;
        }
        assert(x == W && area > 0);
        max_spanning = int(min(Wide(MAX_TILES+1),area/(Wide(L)*L)));
        g = gcd(L,gcd(W,H));
        for (auto [x,y] : initial) g = gcd(g,gcd(x,y));
        for (Rect z : holes) g = gcd(g,gcd(gcd(z.x,z.X),gcd(z.y,z.Y)));
        W /= g;
        H /= g;
        L /= g;
        key = {W,H,L,ll(initial.size())};
        for (auto& [x,y] : initial) {
            x /= g;
            y /= g;
            key.insert(key.end(),{x,y});
        }
        for (Rect& z : holes) {
            z.x /= g;
            z.y /= g;
            z.X /= g;
            z.Y /= g;
            key.insert(key.end(),{z.x,z.y,z.X,z.Y});
        }
    }

    // Restore the common unit 1/d in the unnormalized parent box.
    Cube lift(const Region& s, ll d, Sq t) const {
        Cube c;
        c.s = small(Wide(t.s)*g);
        c.x[a] = far ? small(Wide(s.length(a))*d-c.s) : 0;
        c.x[u] = small((rx ? Wide(W)*d-t.x-t.s : Wide(t.x))*g);
        c.x[v] = small((ry ? Wide(H)*d-t.y-t.s : Wide(t.y))*g);
        return c;
    }
};

Panel choose(const Region& s, int a, bool far) {
    // These eight scans give the same geometric tilings. Choose the
    // orientation with fewest holes, using the height and key for ties.
    optional<Panel> best;
    for (int b = 0; b < 8; ++b) {
        Panel z(s,a,far,(a+1+b/4)%3,b&1,b&2);
        if (!best || tuple(z.holes.size(), z.H!=z.L, z.key) <
                     tuple(best->holes.size(), best->H!=best->L, best->key))
            best.emplace(move(z));
    }
    return move(*best);
}

// Refine all three coordinate lists by the new endpoints. Erase only
// occupied cells. A failed erasure means overlap or protrusion.
bool remove_face(const Region& parent, const Panel& panel, const Face& f, Region& rem) {
    vector<Cube> cubes;
    for (Sq tile : f.v) cubes.push_back(panel.lift(parent,f.d,tile));
    vector<ll> coord[3];
    vector<int> source[3];
    for (int d = 0; d < 3; ++d) {
        vector<ll> original{0};
        for (ll w : parent.w[d])
            original.push_back(small(Wide(original.back())+Wide(w)*f.d));
        auto& list = coord[d];
        list = original;
        for (const Cube& c : cubes) {
            list.push_back(c.x[d]);
            list.push_back(small(Wide(c.x[d])+c.s));
        }
        sort(list.begin(),list.end());
        list.erase(unique(list.begin(),list.end()),list.end());
        if (list.front() != 0 || list.back() != original.back())
            throw logic_error("lift outside bounding box");
        int i = 0;
        for (int j = 1; j < int(list.size()); ++j) {
            if (list[j-1] == original[i+1]) ++i;
            assert(original[i] <= list[j-1] && list[j] <= original[i+1]);
            source[d].push_back(i);
            rem.w[d].push_back(list[j]-list[j-1]);
        }
    }
    rem.a.reserve(rem.dimensions());
    for (int z : source[2])
    for (int y : source[1])
    for (int x : source[0])
        rem.a.push_back(parent.a[x+y*parent.stride[1]+z*parent.stride[2]]);
    for (const Cube& c : cubes) {
        int lo[3], hi[3];
        for (int d = 0; d < 3; ++d) {
            auto& list = coord[d];
            auto get = [&](ll x) {
                auto it = lower_bound(list.begin(),list.end(),x);
                assert(it != list.end() && *it == x);
                return int(it-list.begin());
            };
            lo[d] = get(c.x[d]);
            hi[d] = get(c.x[d]+c.s);
            assert(lo[d] < hi[d]);
        }
        for (int z = lo[2]; z < hi[2]; ++z)
        for (int y = lo[1]; y < hi[1]; ++y)
        for (int x = lo[0]; x < hi[0]; ++x) {
            auto& cell = rem.a[x+y*rem.stride[1]+z*rem.stride[2]];
            if (!cell) return false;
            cell = 0;
        }
    }
    return true;
}
