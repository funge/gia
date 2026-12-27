"""Compare the direct integer sweep with independent edge enumeration."""
import subprocess
import sys

from check_box import continuous, fixtures, request_line, root_cases
from check_dot import rounded_pair
from check_two_hidden import net, oracle


def cases():
    # These cases have a zero, a sign change, or invalid data.
    bad = {"kink", "first_touch", "second_touch", "second_cross", "reversed", "nan", "infinite"}
    for name, data in fixtures():
        yield name, data, name not in bad
    for i, data in enumerate(root_cases()):
        yield f"root{i}", data, True

    big = float.fromhex("0x1.fffffffffffffp1023")
    # An intermediate first activation exceeds MAX. The second layer
    # ignores it, with residual 1/4, so even its weight gradient fits.
    data = net([(2, 3)], [(big,)], [0], [(0,)], [1], [1], 0, 0.75)
    assert oracle(data) is None
    yield "activation_overflow", data, True
    for sign in [1, -1]:
        yield f"max_{sign}", net([], [], [], [], [], [], sign*big, 0), True
        yield f"beyond_{sign}", net([], [], [], [], [], [], sign*big, -sign*2**-1074), True
        yield f"half_{sign}", net([(-0., 0.)], [(0,)], [1], [(0,)], [0.5], [0],
                                 sign*2**-1074, 0), True


def expected(data):
    result = []
    for lo, hi in continuous(data):
        lower, upper = rounded_pair(lo), rounded_pair(hi)
        if lower is None or upper is None:
            return None
        result.append((lower[0], upper[1]))
    return result


def check(exe):
    requests, answers = [], []
    for name, data, stable in cases():
        answer = expected(data) if stable else None
        if name in ("activation_overflow", "recover", "third", "first_tiny", "second_tiny"):
            assert answer is not None
        if name.startswith("beyond_"):
            assert answer is None
        for mode in range(4):
            # Like --two-hidden, the direct mode needs no depth or tolerance.
            row = request_line(data, mode, 0, 0).split()
            requests.append(" ".join(row[:4]+row[6:]))
            answers.append((name, mode, answer))
    rows = subprocess.run([exe, "--box-complete"], input="\n".join(requests)+"\n", text=True,
                          check=True, capture_output=True, timeout=120).stdout.splitlines()
    successes = 0
    for (name, mode, answer), row in zip(answers, rows, strict=True):
        tag, raw, env, flags = row.split()
        assert tag == "COMPLETE_BOX" and env == "restored" and flags in ("clean", "denormal")
        got = None if raw == "none" else [tuple(map(int, p.split(":"))) for p in raw.split(",")]
        assert got == answer, (name, mode, got, answer)
        successes += got is not None
    print(f"PASS {len(rows)} complete box calls, {successes} optimal tables, "
          f"{len(rows)-successes} expected unknowns across four caller modes")


if __name__ == "__main__":
    check(sys.argv[1])
