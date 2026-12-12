"""Print the independent high-precision reference cases used in tests/it/tissues.rs.

Run: python3 verification/schreiner_reference.py
Only the final result is rounded to binary64. ln(2), rate, and the exponential
are evaluated at 100 decimal digits; this is a test oracle, not a formal proof.
"""
from decimal import Decimal, localcontext

CASES = [
    (0.0, 1.0, 2.0, 4.0),
    (3.0, 2.0, 1.0, 4.0),
    (1.0, 1.0, 4.0, 1.0),
    (2.0, 4.0, 1.0, 1.0),
    (1.0, 1.0, 2.0, 0.01),
]

with localcontext() as context:
    context.prec = 100
    k = Decimal(2).ln() / Decimal(4)
    for case in CASES:
        initial, start, end, duration = map(Decimal.from_float, case)
        rate = (end - start) / duration
        decay = (-k * duration).exp()
        result = start + rate * (duration - 1 / k) - (start - initial - rate / k) * decay
        print((*case, float(result)))
