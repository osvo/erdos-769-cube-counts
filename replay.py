"""Audit the posted records, and optionally recompute every entry on Linux.

Run Python without -O. No packages, network requests or downloaded data are needed.
Run --full to perform the computational part of the proof.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
from time import monotonic

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
HERE = Path(__file__).resolve().parent
CERT = HERE/'certificate'
LIMIT = 47
A = {1, 8, 15, 20, 22, 27, 29, 34, 36, 38, 39, 41, 43, 45, 46}
BAD = [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23,
       24, 25, 26, 28, 30, 31, 32, 33, 35, 37, 40, 42, 44, 47]
BREAKS = [0, 1, 2, 3, 4, 11, 20, 45, 75, 134, 215, 285, 415, 665, 980, 1260,
          1561, 1800, 2180, 2600, 3020, 3420, 3862, 4220, 4760, 5300, 5900,
          6440, 6950, 7550, 8080, 8610, 9152]
SHA = {
    "roots.txt": "8950329e998212c5a954ad725afe6651a511809feeae5e05fe551b3b671ec407",
    "masks.txt": "a97d8a969904e4b41d6bb6dc8b214ebf84a51525e31464d54c5e065d480c7440",
    "all.txt": "5ea3c471d8e329a661bde8aeab7cab485bfb8cbf0f7a1a6cbacdd1dc1fd6769e",
}
FLAGS = ['-O3', '-std=c++20', '-march=native', '-D_GLIBCXX_ASSERTIONS',
         '-fsanitize=bounds,signed-integer-overflow', '-fno-sanitize-recover=all']


def line(b, d, tiles):
    return ' '.join(map(str, [b, len(tiles), d] + [a for t in tiles for a in t])) + '\n'


def orbit(v, d):
    return {tuple(sorted((d-x-s if g & 2 else x, d-y-s if g & 4 else y, s)
                         for a, b, s in v
                         for x, y in ([(b, a)] if g & 1 else [(a, b)])))
            for g in range(8)}


def record(row):
    b, n, d, *r = map(int, row.split())
    assert d >= 1 and 1 <= n <= 17 and len(r) == 3*n
    tiles = tuple(sorted(zip(r[::3], r[1::3], r[2::3])))
    assert gcd(d, *r) == 1
    assert all(0 <= x <= d-s and 0 <= y <= d-s and s > 0 for x, y, s in tiles)
    assert all(x+s <= a or a+t <= x or y+s <= u or u+t <= y
               for (x, y, s), (a, u, t) in combinations(tiles, 2))
    assert sum(s*s for x, y, s in tiles) == d*d
    assert b == sum(1 + int(x > 0 and y > 0 and x+s < d and y+s < d)
                    for x, y, s in tiles) <= 17
    return b, d, tiles


def digest(txt, name):
    assert hashlib.sha256(txt.encode('ascii')).hexdigest() == SHA[name], name


def audit():
    assert sorted(set(range(1, LIMIT+1))-A) == BAD
    assert all(a+b-1 in A for a in A for b in A if a+b-1 <= LIMIT)
    roots = (CERT/'roots.txt').read_text(encoding='ascii')
    masks = (CERT/'masks.txt').read_text(encoding='ascii')
    digest(roots, 'roots.txt')
    digest(masks, 'masks.txt')
    representatives = [record(r) for r in roots.splitlines()]
    assert len(representatives) == BREAKS[-1]
    assert representatives == sorted(set(representatives))
    orientations = [(1, 1, ((0, 0, 1),))]
    for b, d, v in representatives:
        images = orbit(v, d)
        assert 4 <= b and len(v) >= 4 and v == min(images)
        orientations.extend((b, d, x) for x in images)
    assert len(orientations) == 71715
    all_text = ''.join(line(*t) for t in sorted(orientations))
    digest(all_text, 'all.txt')
    print('Oriented records including the trivial face:', len(orientations))
    print('Nontrivial orbits by cost:', sorted(Counter(b for b,d,v in representatives).items()))
    counts = Counter()
    rows = masks.splitlines()
    assert len(rows) == len(representatives)
    for j, row in enumerate(rows):
        i, n, m = map(int, row.split())
        assert i == j and n == len(representatives[j][2]) and 0 <= m < 2**48
        surviving = {k for k in range(48) if m & (1 << k)}
        assert surviving <= A and all(k >= n for k in surviving)
        counts.update(surviving)
    print('Nonzero masks:', sum(int(r.split()[2]) != 0 for r in rows))
    print('Number of masks retaining each total:', sorted(counts.items()))
    return roots, masks, all_text


def compile_cpp(src, exe, flags=FLAGS):
    subprocess.run(['g++', *flags, str(HERE/src), '-o', str(exe)], check=True)


def spatial(w, jobs, masks):
    def run(pair):
        low, high = pair
        started = monotonic()
        output = w/f'r{low}.txt'
        log = w/f'r{low}.log'
        with output.open('wb') as out, log.open('wb') as err:
            subprocess.run([str(w/'count'), str(w/'roots.txt'), str(low), str(high)],
                           stdout=out, stderr=err, check=True)
        rows = output.read_text(encoding='ascii')
        assert len(rows.splitlines()) == high-low
        assert log.read_text().splitlines()[-1] == f'finished {low} {high}'
        print(f'[{low}, {high}) finished in {monotonic()-started:.1f} s', flush=True)
        return rows

    assert BREAKS[0] == 0 and all(i < j for i,j in zip(BREAKS, BREAKS[1:]))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        combined = ''.join(pool.map(run, zip(BREAKS, BREAKS[1:])))
    assert combined == masks
    print('All 9152 recomputed masks agree with the posted masks.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--records', action='store_true', help='check record consistency only (default)')
    mode.add_argument('--full', action='store_true', help='regenerate the planar and spatial tables')
    mode.add_argument('--controls', action='store_true', help='check small cases against explicit tilings')
    mode.add_argument('--networks', action='store_true', help='run the separate electrical-network check')
    p.add_argument('--work', type=Path, help='new directory for compiled programs and temporary files')
    p.add_argument('--jobs', type=int, default=2, help='number of simultaneous spatial processes')
    a = p.parse_args()
    roots, masks, all_text = audit()
    if not (a.full or a.controls or a.networks):
        print('Record checks only. No enumeration was run.')
        return
    if not a.work or a.jobs <= 0:
        p.error('Provide --work NEW_DIRECTORY and use a positive number of jobs.')
    w = a.work.resolve()
    w.mkdir(parents=True, exist_ok=False)
    if a.controls:
        for name in ('tight', 'lower'):
            compile_cpp(f'controls/{name}.cpp', w/name,
                        ['-O1', '-std=c++20', '-fsanitize=undefined', '-fno-sanitize-recover=all'])
            subprocess.run([str(w/name)], check=True)
    if a.networks:
        compile_cpp('controls/networks.cpp', w/'networks', ['-O2', '-std=c++17'])
        out = w/'networks.txt'
        subprocess.run([str(w/'networks'), '17', '17', str(out)], check=True)
        found = sorted(record(row) for row in out.read_text(encoding='ascii').splitlines())
        assert ''.join(line(*t) for t in found) == all_text
        print('The separate network calculation agrees on all 71715 oriented faces.')
    if a.full:
        compile_cpp('src/faces.cpp', w/'faces')
        compile_cpp('src/count.cpp', w/'count')
        subprocess.run([str(w/'faces'), str(w/'all.txt'), str(w/'roots.txt')], check=True)
        assert (w/'all.txt').read_text(encoding='ascii') == all_text
        assert (w/'roots.txt').read_text(encoding='ascii') == roots
        spatial(w, a.jobs, masks)


if __name__ == '__main__':
    main()
