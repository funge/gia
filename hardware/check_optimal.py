"""Compare compiled stopping, endpoint words and both masks with an edge oracle."""
import subprocess
import sys

from check_box import decoded, fixtures, net, reference, request_line, word


def samples():
    for name, data in fixtures():
        if name in {"rank2", "rank3", "reverse", "third", "veto", "concave", "tied",
                    "adjacent", "first_tiny", "second_tiny", "floor", "square", "cube",
                    "zero_input", "zero_first", "zero_second", "recover", "kink", "skip",
                    "nan", "overflow_dw", "reversed", "four"} or name.startswith("seed"):
            yield name, data
    # Some coefficients pass only one test and others only the other.
    tiny = 2**-1074
    yield "mixed", net([(tiny, 13*tiny)], [(1,)], [0], [(0.5,)], [0], [1], 0, 2)
    for sign in (1, -1):
        # dv = ±2^-1075. The narrowest interval must include a zero.
        yield f"half{sign}", net([(-0., 0.)], [(0,)], [1], [(0,)], [0.5], [0],
                                 sign * 2**-1074, 0)


def check(exe, rational=False):
    client = "rational" if rational else "optimal"
    requests, expected = [], {}
    for name, data in samples():
        ref = reference(data, guided=True, interior=True, affine=True, joint=True,
                        quadratic=True, low_rank=True, witness=True, optimal=True,
                        rational=rational)
        tolerances = [0, 2**-12]
        if name == "mixed":
            tolerances.append(2**-56)
        if name == "third":
            tolerances.extend([-1, float("nan"), float("inf")])
        for tol in map(word, tolerances):
            for cap in range(2 if name.startswith("seed") else 5):
                key = name, tol, cap
                expected[key] = ref(tol, cap)
                for mode in range(4):
                    requests.append((key, mode, request_line(data, mode, cap, tol)))

    def run(arg, lines):
        return subprocess.run([exe, "--box-"+arg], input="\n".join(lines)+"\n", text=True,
                              capture_output=True, check=True, timeout=120).stdout.splitlines()

    rows = run(client, [line for _, _, line in requests])
    costs = {}
    successes = 0
    for (key, mode, _), row in zip(requests, rows, strict=True):
        name, tol, cap = key
        tag, out, env, status, count, acc, tight = row.split()
        assert tag == client.upper()+"_BOX" and env == "restored" and status in ("clean", "denormal")
        assert costs.setdefault(key, int(count)) == int(count)
        prev = expected.get((name, tol, cap-1))
        if out == "none":
            assert acc == tight == "-" and expected[key] is None and prev is None, (key, mode)
            continue
        successes += 1
        pairs = [tuple(map(int, a.split(":"))) for a in out.split(",")]
        assert set(acc+tight) <= {"0", "1"}
        got = [(p, a == "1", b == "1") for p, a, b in zip(pairs, acc, tight, strict=True)]
        assert got == expected[key], (key, mode, got, expected[key])
        if prev:
            for (before, *_), after in zip(prev, pairs, strict=True):
                l, u = decoded(before)
                a, b = decoded(after)
                assert l <= a <= b <= u
        if not tol and (name == "third" or name.startswith("half")):
            assert "0" in acc and "0" not in tight
        if rational:
            assert "0" not in tight, (key, tight)
            continue
        if not tol and name == "first_tiny":
            assert "1" in tight and "0" in tight
        if name == "mixed" and tol == word(2**-56):
            assert (acc, tight) == ("101010", "111101")
    # Only two extra directed subtractions at the root are needed for
    # the mixed stop, even though both separate masks have missing bits.
    assert costs["mixed", word(2**-56), 4] == costs["mixed", word(2**-56), 0] + (0 if rational else 2)
    for name in ("third", "rank2", "rank3"):
        line = next(line for key, mode, line in requests if key == (name, 0, 4) and not mode)
        baseline = int(run("witness", [line])[0].split()[4])
        assert costs[name, 0, 0] == costs[name, 0, 4] < baseline
    print(f"PASS {len(rows)} {client} box calls, {successes} enclosures, "
          f"{len(rows)-successes} unknowns across four rounding modes")


if __name__ == "__main__":
    check(sys.argv[1])
    check(sys.argv[1], rational=True)
