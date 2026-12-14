import DecoSpec.Binary64

/-! Encoding boundary checks, compiled by the default target. These catch
off-by-one changes in the exponent bias, hidden bit and subnormal convention. -/
namespace DecoSpec

-- The subnormal checks evaluate powers up to 2^1074, past the default limit.
set_option exponentiation.threshold 1100

example : binary64Decode false 0 0 = 0 := by norm_num [binary64Decode]
example : binary64Decode true 0 0 = 0 := by norm_num [binary64Decode]

example : binary64Decode false 0 1 = (2 : ℝ) ^ (-1074 : ℤ) := by
  norm_num [binary64Decode]

example : binary64Decode true 0 1 = -(2 : ℝ) ^ (-1074 : ℤ) := by
  norm_num [binary64Decode]

example : binary64Decode false 1 0 = (2 : ℝ) ^ (-1022 : ℤ) := by
  norm_num [binary64Decode]

example : binary64Decode false 1 0 - binary64Decode false 0 (2 ^ 52 - 1) =
    (2 : ℝ) ^ (-1074 : ℤ) := by norm_num [binary64Decode]

example : binary64Decode false 1023 0 = 1 := by norm_num [binary64Decode]

example : binary64Decode false 2046 (2 ^ 52 - 1) = binary64Max := by
  norm_num [binary64Decode, binary64Max]

example : binary64Decode true 2046 (2 ^ 52 - 1) = -binary64Max := by
  norm_num [binary64Decode, binary64Max]

end DecoSpec
