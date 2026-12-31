#pragma once
#include "linear.hpp"

struct Run {
    Expr x, y;            // left endpoint and height
    bool full, rises;     // rises compares this run with its left neighbour
};

struct Skyline {
    Run v[RUNS];
    int n;
    int trough() const {
        int j = n - 1;
        while (j && v[j].rises) --j;
        return j;
    }

    // Count unfinished runs with high walls immediately to the left,
    // and separately to the right. Each collection demands distinct tiles.
    int required() const {
        int a = 0, b = 0;
        for (int i = 0; i < n; ++i) {
            if (v[i].full) continue;
            a += !i || !v[i].rises;
            b += i + 1 == n || v[i + 1].rises;
        }
        return max(a,b);
    }

    int raised() const {
        int r = 0;
        for (int i = 0; i < n; ++i)
            r += !v[i].full && !v[i].y.zero();
        return r;
    }

    // The new top is compared with the run just to the left (sl) and,
    // when the full width is used, with the one on the right (sr).
    void place(Skyline& result, int j, Expr X, Expr Y,
               bool wide, bool top, int sl, int sr) const {
        if (n >= RUNS) throw overflow_error("skyline capacity");
        int m = 0;
        for (int i = 0; i < j; ++i) result.v[m++] = v[i];
        if (!j || sl) result.v[m++] = {v[j].x, Y, top, sl > 0};
        if (!wide) result.v[m++] = {X, v[j].y, false, false};
        for (int i = j+1; i < n; ++i) {
            Run a = v[i];
            if (wide && i == j+1) {
                if (!sr) continue;
                a.rises = sr < 0;
            }
            result.v[m++] = a;
        }
        result.n = m;
    }
};

struct Face {
    int cost;
    ll d;
    vector<Sq> v;  // all coordinates and sides have denominator d
};

struct Sweep {
    ll W, H, L;
    int budget, max_tiles;
    vector<Rect> holes;
    function<void(Face)> save;

    Skyline profile[DEPTH];
    System sys[DEPTH];
    Expr ox[MAX_TILES], oy[MAX_TILES];
    Inequality strict[DEPTH * 7];
    int used;
    ll nodes = 0, solutions = 0;
    int peak_depth = 0, peak_runs = 0, peak_holes = 0, peak_free = 0;

    bool test(const System& s, int start) const {
        Feasible box(L);
        for (int i = start; i < used; ++i) {
            Row a;
            s.difference(a, strict[i].left, strict[i].right);
            if (!box.positive(a, s.f)) return false;
        }
        return true;
    }

    // Compare x to y with sign -1, 0 or 1. Only strict signs go onto
    // the stack. Equalities are immediately imposed on the child system.
    bool compare(System& s, int n, Expr x, Expr y, int sign) {
        if (!sign) return s.equate(n,x,y);
        if (used >= int(size(strict))) throw overflow_error("signs");
        if (sign < 0) swap(x,y);
        strict[used++] = {x,y};
        return true;
    }

    void accept(const System& s, int n, int cost) {
        if (s.f) throw logic_error("non-rigid completion");
        vector<Sq> v;
        ll g = s.D;
        for (int i = 0; i < n; ++i) {
            Sq t{s.value(ox[i]), s.value(oy[i]), s.side[i].a[0]};
            if (t.s <= 0) throw logic_error("invalid side");
            g = gcd(g,t.s);
            v.push_back(t);
        }
        for (Sq& t : v) {
            if (t.x % g || t.y % g) throw logic_error("scale");
            t.x /= g;
            t.y /= g;
            t.s /= g;
        }
        ++solutions;
        save({cost, s.D/g, move(v)});
    }

    // The input and all fixed rectangles lie in [0,W] x [0,H].
    // L is the shortest box side and is at most both W and H.
    void run(int free_slots, const vector<pair<ll,ll>>& bottom = {{0,0}}) {
        if (holes.size() > MAX_HOLES || max_tiles > MAX_TILES ||
            max_tiles < 1 || free_slots < 0 || free_slots > max_tiles ||
            bottom.empty() || bottom.size() + DEPTH > RUNS)
            throw overflow_error("planar bounds");
        assert(L > 0 && L <= min(W,H) && bottom.front().first == 0);
        peak_holes = max(peak_holes, int(holes.size()));
        used = 0;
        Skyline& p = profile[0];
        p.n = 0;
        for (auto [x,y] : bottom) {
            int i = p.n++;
            if (i) assert(bottom[i-1].first < x && bottom[i-1].second != y);
            assert(0 <= y && y <= H && 0 <= x && x < W);
            p.v[i] = {{x},{y}, y==H, i && bottom[i-1].second < y};
        }
        sys[0].D = 1;
        sys[0].f = 0;
        visit(0,0,0,bit(holes.size())-1,free_slots);
    }

    static pair<int,int> signs(bool present, bool full, bool top) {
        if (!present || (full && top)) return {0,0};
        if (top) return {1,1};
        if (full) return {-1,-1};
        return {-1,1};
    }

    void visit(int level, int n, int cost, Mask rem, int slots) {
        if (level >= DEPTH || n > max_tiles || cost > budget)
            throw logic_error("sweep bounds");
        const Skyline& p = profile[level];
        const System& old = sys[level];
        peak_depth = max(peak_depth,level);
        peak_runs = max(peak_runs,p.n);
        peak_free = max(peak_free,old.f);
        if (p.n == 1 && p.v[0].full) {
            if (!rem) {
                if (!test(old,0)) throw logic_error("stored strict sign");
                accept(old,n,cost);
            }
            return;
        }
        int h = popcount(rem);
        bool charged = L < min(W,H);
        int need = max(0, p.required() - h);
        if (n + need > max_tiles || need > budget - cost + (charged ? 0 : slots))
            return;

        // A fixed rectangle can eliminate two raised runs. A spanning
        // square at cost one can eliminate one extra. A free one spanning
        // H cannot lower this count, one spanning W can do so only at
        // completion and by at most one.
        int extra = charged ? min(slots,budget-cost) : int(H != L && slots > 0);
        if (cost + p.raised() > budget + 2*h + extra) return;
        if (level+1 >= DEPTH) throw overflow_error("sweep depth");
        ++nodes;
        int j = p.trough();
        auto [x, y, full, up] = p.v[j];
        assert(!full);
        bool left = j > 0, right = j + 1 < p.n;
        Expr wall = right ? p.v[j+1].x : Expr{W};
        System& child = sys[level+1];
        int mark = used;
        Row X0,Y0;
        old.difference(X0,x);
        old.difference(Y0,y);
        bool x_known = !X0.pivot(old.f), y_known = !Y0.pivot(old.f);
        ll bound = L;
        bool blocked = false;

        // Try each fixed rectangle at the current corner, leaving the
        // number, cost and size variables of ordinary squares unchanged.
        for (Mask z = rem; z; z &= z-1) {
            int i = countr_zero(z);
            Rect a = holes[i];
            ll D = old.D;
            if (x_known && y_known && X0.a[0] < Wide(a.X)*D && Y0.a[0] < Wide(a.Y)*D) {
                Wide room = max(Wide(a.x)*D-X0.a[0], Wide(a.y)*D-Y0.a[0]);
                if (room <= 0) blocked = true;
                else if (room % D == 0) bound = min(bound,small(room/D));
            }
            if ((x_known && X0.a[0] != Wide(a.x)*D) ||
                (y_known && Y0.a[0] != Wide(a.y)*D)) continue;
            bool top = a.Y == H;
            for (int wide : {0,1}) {
                bool touch = right && wide;
                auto [l0,l1] = signs(left,left && p.v[j-1].full,top);
                auto [r0,r1] = signs(touch,touch && p.v[j+1].full,top);
                for (int sl = l0; sl <= l1; ++sl)
                for (int sr = r0; sr <= r1; ++sr) {
                    child.copy(old,n);
                    used = mark;
                    if (!child.equate(n,x,{a.x}) || !child.equate(n,y,{a.y})) continue;
                    if (!compare(child,n,{a.X},wall,wide?0:-1)) continue;
                    if (left && !compare(child,n,{a.Y},p.v[j-1].y,sl)) continue;
                    if (touch && !compare(child,n,{a.Y},p.v[j+1].y,sr)) continue;
                    if (!test(child,child.f == old.f ? mark : 0)) continue;
                    p.place(profile[level+1],j,{a.X},{a.Y},wide,top,sl,sr);
                    visit(level+1,n,cost,rem ^ bit(i),slots);
                }
            }
        }
        used = mark;
        if (blocked || n == max_tiles || (cost == budget && (charged || !slots))) return;

        ox[n] = x;
        oy[n] = y;
        Expr X = x.add(n), Y = y.add(n), side{0,bit(n)};
        for (int wide : {0,1})
        for (int top : {0,1}) {
            bool touch = right && wide;
            bool perimeter = !left || y.zero() || (!right && wide) || top;
            bool spans = (W == L && !left && !right && wide)
                      || (H == L && y.zero() && top);
            // If L = W or L = H, contact signs already distinguish
            // side L exactly. Otherwise compare the size to L directly.
            int low = charged ? 0 : int(spans);
            int high = min(slots, charged ? 1 : int(spans));
            auto [l0,l1] = signs(left,left && p.v[j-1].full,top);
            auto [r0,r1] = signs(touch,touch && p.v[j+1].full,top);
            for (int big = low; big <= high; ++big) {
                int nc = cost + (big ? int(charged) : (perimeter ? 1 : 2));
                if (nc > budget) continue;
                for (int sl = l0; sl <= l1; ++sl)
                for (int sr = r0; sr <= r1; ++sr) {
                    used = mark;
                    child.copy(old,n,true);
                    child.side[n].reset(child.f);
                    child.side[n].a[child.f] = old.D;
                    if (!compare(child,n+1,side,{0},1)) continue;
                    if (!compare(child,n+1,X,wall,wide?0:-1)) continue;
                    if (!compare(child,n+1,Y,{H},top?0:-1)) continue;
                    if (left && !compare(child,n+1,Y,p.v[j-1].y,sl)) continue;
                    if (touch && !compare(child,n+1,Y,p.v[j+1].y,sr)) continue;
                    if (charged && !compare(child,n+1,side,{L},big?0:-1)) continue;
                    if (!test(child,child.f < old.f ? 0 : mark)) continue;
                    auto& t = child.side[n];
                    if (bound < L && !t.pivot(child.f) && t.a[0] > Wide(bound)*child.D)
                        continue;
                    p.place(profile[level+1],j,X,Y,wide,top,sl,sr);
                    visit(level+1,n+1,nc,rem,slots-big);
                }
            }
        }
        used = mark;
    }
};
