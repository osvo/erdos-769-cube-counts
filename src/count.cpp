#include "panel.hpp"

// Bit k is retained when k additional tiles have not been excluded.
Mask convolution(Mask x, Mask y) {
    Mask result = 0;
    for (; y; y &= y-1) result |= x << countr_zero(y);
    // All counts are nonnegative. Bits above 47 can be discarded.
    return result & through(MAX_TILES);
}

struct Answer {
    int cap = -1;
    Mask bits = 0;
};
struct Catalogue {
    int cost = -1, tiles = -1;
    vector<Face> faces;
};

struct Counter {
    Sweep scan;
    map<Key, Answer> memo;
    map<Key, Catalogue> menus;
    ll queried = 0, generated = 0, cuts = 0, passed = 0;

    // Return a private snapshot. Recursive calls can enlarge a catalogue.
    vector<Face> candidates(const Panel& p, int budget, int M) {
        auto& entry = menus[p.key];
        if (entry.cost < budget || entry.tiles < M) {
            entry.cost = max(entry.cost,budget);
            entry.tiles = max(entry.tiles,M);
            entry.faces.clear();
            scan.W = p.W;
            scan.H = p.H;
            scan.L = p.L;
            scan.budget = entry.cost;
            scan.max_tiles = entry.tiles;
            scan.holes = p.holes;
            scan.save = [&](Face f) { entry.faces.push_back(move(f)); };
            scan.run(min(p.max_spanning,entry.tiles),p.initial);
            stable_sort(entry.faces.begin(),entry.faces.end(),[](const Face& x, const Face& y) {
                return x.cost < y.cost;
            });
        }
        return entry.faces;
    }

    Mask combine(const vector<Region>& parts, int M) {
        if (M < 0) return 0;
        vector<int> needed;
        int lower = 0;
        for (const Region& s : parts) {
            needed.push_back(s.lower());
            lower += needed.back();
            if (lower > M) return 0;
        }
        Mask bits = 1;
        for (int j = 0; j < int(parts.size()); ++j) {
            lower -= needed[j];
            int cap = M - lower - countr_zero(bits);
            Mask z = solve(parts[j],cap);
            bits = convolution(bits,z) & through(M-lower);
            if (!bits) break;
        }
        return bits;
    }

    Mask solve(const Region& s, int M) {
        ++queried;
        // A component here is a proper subregion of the original cube.
        if (s.cube()) return M >= 1 ? bit(1) : 0;
        if (M < 2) return 0;
        auto& stored = memo[s.key()];
        if (stored.cap >= M) return stored.bits & through(M);
        ++generated;
        int budget = (2*M + s.corners())/6;
        Mask bits = 0;
        set<Key> seen;
        for (int plane = 5; plane >= 0; --plane) {
            Panel p = choose(s,plane/2,plane%2);
            if (p.max_spanning > M) continue;
            if (p.L < min(p.W,p.H) && p.max_spanning > budget) continue;
            for (auto& f : candidates(p,budget,M)) {
                if (f.cost > budget) break;
                int h = int(f.v.size());
                if (!h) throw logic_error("empty footprint");
                if (h > M) continue;
                Region child;
                ++cuts;
                if (!remove_face(s,p,f,child) || child.lower() > M-h) continue;
                ++passed;
                auto parts = child.split();
                // Concatenation is uniquely decodable. Each key begins
                // with three dimensions, fixing the rest of its length.
                Key k{h};
                for (const Region& t : parts) {
                    Key a = t.key();
                    k.insert(k.end(),a.begin(),a.end());
                }
                if (!seen.insert(move(k)).second) continue;
                bits |= combine(parts,M-h) << h;
            }
        }
        // If earlier calls retained extra counts, keeping them remains safe.
        stored = {M, bits | stored.bits};
        return stored.bits;
    }

    Mask extend(const Face& f) {
        Region unit;
        for (auto& a : unit.w) a = {1};
        unit.dimensions();
        unit.a = {1};
        Panel bottom(unit,2,false,0,false,false);
        Region rem;
        if (!remove_face(unit,bottom,f,rem)) throw logic_error("invalid first face");
        int placed = int(f.v.size());
        return combine(rem.split(),MAX_TILES-placed) << placed;
    }

    void report(int n) const {
        cerr << "roots " << n << " queries " << queried << " regions " << generated
             << " nodes " << scan.nodes << " faces " << scan.solutions
             << " cuts " << cuts << " passed " << passed
             << " depth " << scan.peak_depth << " runs " << scan.peak_runs
             << " holes " << scan.peak_holes << " free " << scan.peak_free << endl;
    }
};

Counter counter;

Mask allowed() {
    Mask a = 0;
    for (int k : {1,8,15,20,22,27,29,34,36,38,39,41,43,45,46}) a |= bit(k);
    for (int r = 1; r <= MAX_TILES; ++r)
    for (int s = 1; r+s-1 <= MAX_TILES; ++s)
        if ((a & bit(r)) && (a & bit(s))) assert(a & bit(r+s-1));
    return a;
}

int main(int argc, char** argv) {
    if (argc != 4) throw invalid_argument("count representatives.txt begin end");
    int lo = stoi(argv[2]), hi = stoi(argv[3]);
    if (lo < 0 || hi <= lo) throw invalid_argument("range");
    ifstream in(argv[1]);
    Mask good = allowed();
    for (int i = 0; i < hi; ++i) {
        int n;
        Face f;
        if (!(in >> f.cost >> n >> f.d) || n < 4 || n > 17 || f.d <= 0)
            throw runtime_error("missing or invalid root");
        f.v.resize(n);
        for (Sq& t : f.v)
            if (!(in >> t.x >> t.y >> t.s)) throw runtime_error("short record");
        if (i < lo) continue;
        cerr << "begin " << i << " cost " << f.cost << " count " << n << endl;
        Mask result = counter.extend(f);
        cout << i << " " << n << " " << result << endl;
        if (!cout) throw runtime_error("write error");
        if (result & ~good) throw logic_error("unlisted survivor");
        counter.report(i+1-lo);
        if (counter.memo.size()+counter.menus.size() > 750000) {
            counter.memo.clear();
            counter.menus.clear();
        }
    }
    cerr << "finished " << lo << " " << hi << endl;
}
