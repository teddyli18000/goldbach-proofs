import Mathlib

-- General-purpose Lean elaboration and arithmetic sanity checks.
example (n : ℕ) : n + 0 = n := by simp

example (x y : ℝ) : 0 ≤ (x - y)^2 := sq_nonneg _
