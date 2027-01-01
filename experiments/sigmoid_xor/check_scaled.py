"""Numerical regression for n times the Figure 3 batch loss through 100,000."""

from decimal import Decimal, localcontext

from check import aggregate, parameters


def replay(steps, path="decimal"):
    """Yield scaled losses on an uninterrupted seven-parameter trajectory."""
    theta = parameters(path)
    shifts = [(0, 0)] * 4
    for n in range(steps + 1):
        loss, *gradient = aggregate(theta, shifts, 1)
        yield n * loss
        if n < steps:
            if path == "binary64":
                # As in check_long, round the gradient once, halve it exactly
                # and round the subtraction. Evaluate loss in high precision.
                theta = [Decimal.from_float(float(p) - float(g) / 2)
                         for p, g in zip(theta, gradient, strict=True)]
            else:
                theta = [p - g / 2 for p, g in zip(theta, gradient, strict=True)]


def check(path):
    values = replay(100_000, path)
    previous = next(values)
    change = Decimal(0)
    turn = None
    for n, current in enumerate(values, start=1):
        delta = current - previous
        assert delta != 0, f"tie at step {n}"
        if delta < 0 and turn is None:
            turn = n - 1
            print(f"{path} peak at {turn:,} updates = {previous:.16f}")
            print(f"Adjacent changes {change:+.10E}, {delta:+.10E}")
            assert Decimal("2.7e-10") < -delta < Decimal("2.8e-10")
            assert change > -delta  # The next state is second, ahead of the previous one.
            if path == "binary64":
                assert Decimal("17.340253848763") < previous < Decimal("17.340253848766")
        if turn is not None:
            assert delta < 0, f"another turn at step {n}"
        previous, change = current, delta
    assert turn == 19_558, turn
    print(f"At {n:,} updates = {previous:.16f}")


def main():
    with localcontext() as ctx:
        ctx.prec = 80
        for path in ("decimal", "binary64"):
            check(path)


if __name__ == "__main__":
    main()
