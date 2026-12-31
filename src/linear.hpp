#pragma once
// The elimination accounts for arbitrary positive real sides. A free parameter
// is always one of the original sides, never an arbitrary linear combination.
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Assertions must be active
#endif
using namespace std;

using ll = long long;
using Wide = __int128_t;
using Mask = unsigned long long;
constexpr int MAX_TILES = 47, MAX_HOLES = 60;
constexpr int DEPTH = MAX_TILES + MAX_HOLES + 1;
constexpr int RUNS = 224;
constexpr int UNIT = 100000;

inline ll small(Wide n) {
    if (n > LLONG_MAX / 4 || n < LLONG_MIN / 4)
        throw overflow_error("integer size");
    return ll(n);
}

inline Mask bit(int i) {
    assert(i >= 0 && i < 64);
    return 1ULL << i;
}

inline Mask through(int i) {
    return i < 0 ? 0 : bit(i + 1) - 1;
}

struct Sq {
    ll x, y, s;
    auto operator<=>(const Sq&) const = default;
};

struct Rect {
    ll x, y, X, Y;
    auto operator<=>(const Rect&) const = default;
};

// A coordinate is an integer plus a sum of distinct side lengths.
// An extension across tile j always uses a new index.
struct Expr {
    ll base;
    Mask sides = 0;
    Expr add(int j) const {
        assert(!(sides & bit(j)));
        return {base, sides | bit(j)};
    }
    bool zero() const { return base == 0 && sides == 0; }
};

struct Row {
    ll a[MAX_TILES + 1];     // constant term at index 0
    void reset(int f) { fill(a, a + f + 1, 0LL); }
    int pivot(int f) const {
        while (f && !a[f]) --f;
        return f;
    }
};

// Every row represents a side, with common positive denominator D.
// The live columns are 0,...,f. Only the first n rows are defined.
struct System {
    ll D;
    int f;
    Row side[MAX_TILES];

    void copy(const System& old, int n, bool add_column = false) {
        D = old.D;
        f = old.f;
        if (add_column && f == MAX_TILES) throw overflow_error("parameters");
        for (int i = 0; i < n; ++i) {
            copy_n(old.side[i].a, f + 1, side[i].a);
            if (add_column) side[i].a[f + 1] = 0;
        }
        if (add_column) ++f;
    }

    void difference(Row& out, Expr u, Expr v = {0}) const {
        out.reset(f);
        out.a[0] = small((Wide(u.base) - v.base) * D);
        for (Mask z = u.sides ^ v.sides; z; z &= z - 1) {
            int i = countr_zero(z);
            int sign = (u.sides & bit(i)) ? 1 : -1;
            for (int j = 0; j <= f; ++j)
                out.a[j] = small(Wide(out.a[j]) + sign * side[i].a[j]);
        }
    }

    // Impose a single affine equation by solving for the last variable
    // with nonzero coefficient. All divisions are checked.
    bool equate(int n, Expr lhs, Expr rhs) {
        Row b;
        difference(b, lhs, rhs);
        int k = b.pivot(f);
        if (!k) return b.a[0] == 0;
        if (b.a[k] < 0)
            for (int j = 0; j <= f; ++j) b.a[j] = -b.a[j];
        for (int i = 0; i < n; ++i) {
            Row& v = side[i];
            ll u = v.a[k];
            for (int j = 0; j <= f; ++j) {
                if (j == k) continue;
                Wide a = Wide(b.a[k]) * v.a[j] - Wide(b.a[j]) * u;
                if (a % D != 0) throw logic_error("nonexact division");
                v.a[j] = small(a / D);
            }
            if (k != f) v.a[k] = v.a[f];
        }
        D = b.a[k];
        --f;
        return true;
    }

    ll value(Expr v) const {
        if (f) throw logic_error("underdetermined evaluation");
        Wide x = Wide(v.base) * D;
        for (Mask z = v.sides; z; z &= z - 1) x += side[countr_zero(z)].a[0];
        return small(x);
    }
};

struct Inequality {
    Expr left, right;  // left > right
};

// On the free box [0,L]^f use an upper bound for the gap. In dimension
// one also intersect the open half-lines exactly. In greater dimension
// retaining infeasible systems is harmless. Leaves have f = 0.
struct Feasible {
    ll L, lo = 0, den_lo = 1, hi, den_hi = 1;
    Feasible(ll limit) : L(limit), hi(limit) {}
    bool positive(const Row& r, int f) {
        const ll x = r.a[0];
        if (!f) return x > 0;
        if (f == 1) {
            const ll y = r.a[1];
            if (!y) return x > 0;
            if (y > 0 && Wide(-x) * den_lo > Wide(lo) * y) {
                lo = -x;
                den_lo = y;
            }
            if (y < 0 && Wide(x) * den_hi < Wide(hi) * (-y)) {
                hi = x;
                den_hi = -y;
            }
            return Wide(lo) * den_hi < Wide(hi) * den_lo;
        }
        Wide top = x;
        for (int j = 1; j <= f; ++j)
            if (r.a[j] > 0) top += Wide(r.a[j]) * L;
        return top > 0;
    }
};
