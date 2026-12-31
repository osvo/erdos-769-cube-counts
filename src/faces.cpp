#include "sweep.hpp"

Sweep scan;
using Record = tuple<int,ll,vector<Sq>>;

vector<Sq> transform(ll d, const vector<Sq>& v, int g) {
    auto z = v;
    for (Sq& t : z) {
        if (g & 1) swap(t.x,t.y);
        if (g & 2) t.x = d-t.x-t.s;
        if (g & 4) t.y = d-t.y-t.s;
    }
    sort(z.begin(),z.end());
    return z;
}

void write(ostream& out, const Record& record) {
    const auto& [b,d,v] = record;
    out << b << " " << v.size() << " " << d;
    for (Sq s : v) out << " " << s.x << " " << s.y << " " << s.s;
    out << "\n";
    if (!out) throw runtime_error("face output");
}

// Enumerate from scratch, check every dissection and its entire orbit.
// The one-square face cannot occur in a nontrivial cubing.
int main(int argc, char** argv) {
    if (argc != 3) throw invalid_argument("faces all.txt representatives.txt");
    set<Record> all;
    scan.W = scan.H = scan.L = 1;
    scan.budget = scan.max_tiles = 17;
    int trivial = 0;
    scan.save = [&](Face f) {
        ll d = f.d;
        int b = 0;
        Wide area = 0;
        for (Sq t : f.v) {
            assert(t.s > 0 && t.x >= 0 && t.y >= 0 && t.x+t.s <= d && t.y+t.s <= d);
            area += Wide(t.s)*t.s;
            b += 1 + (t.x && t.y && t.x+t.s < d && t.y+t.s < d);
            for (Sq r : f.v) if (r != t)
                assert(t.x+t.s <= r.x || r.x+r.s <= t.x || t.y+t.s <= r.y || r.y+r.s <= t.y);
        }
        assert(area == Wide(d)*d);
        assert(set<Sq>(f.v.begin(),f.v.end()).size() == f.v.size());
        if (f.v.size() == 1) {
            assert(f.cost == 0 && d == 1);
            ++trivial;
        } else assert(b == f.cost && b >= 4 && b <= 17);
        sort(f.v.begin(),f.v.end());
        if (!all.emplace(b,d,move(f.v)).second) throw logic_error("duplicate");
    };
    scan.run(1);
    assert(trivial == 1);
    ofstream out(argv[1]), orbits(argv[2]);
    int reps = 0;
    for (const auto& r : all) {
        const auto& [b,d,v] = r;
        write(out,r);
        if (v.size() == 1) continue;
        bool canon = true;
        for (int g = 1; g < 8; ++g) {
            auto w = transform(d,v,g);
            assert(all.contains({b,d,w}));
            if (w < v) canon = false;
        }
        if (canon) {
            ++reps;
            write(orbits,r);
        }
    }
    out.close();
    orbits.close();
    if (!out || !orbits) throw runtime_error("write error");
    cerr << "oriented " << all.size() << " nontrivial_orbits " << reps
         << " nodes " << scan.nodes << " parameters " << scan.peak_free << endl;
}
