"""Numerical regression for the turn in n times the Figure 3 batch loss."""

from decimal import Decimal, localcontext

from check import aggregate, parameters


def replay(steps):
    """Yield scaled losses on the uninterrupted seven-parameter trajectory."""
    theta = parameters("decimal")
    shifts = [(0, 0)] * 4
    for n in range(steps + 1):
        loss, *gradient = aggregate(theta, shifts, 1)
        yield n * loss
        if n < steps:
            theta = [p - g / 2 for p, g in zip(theta, gradient, strict=True)]


def main():
    with localcontext() as ctx:
        ctx.prec = 80
        values = replay(100_000)
        previous = next(values)
        change = Decimal(0)
        turn = None
        for n, current in enumerate(values, start=1):
            delta = current - previous
            assert delta != 0, f"tie at step {n}"
            if delta < 0 and turn is None:
                turn = n - 1
                print(f"Observed peak at {turn:,} updates: {previous:.14f}")
                print(f"Adjacent changes: {change:+.8E}, {delta:+.8E}")
            if turn is not None:
                assert delta < 0, f"another turn at step {n}"
            previous, change = current, delta
        assert turn == 19_558, turn
        print(f"At {n:,} updates: {previous:.14f}")


if __name__ == "__main__":
    main()
