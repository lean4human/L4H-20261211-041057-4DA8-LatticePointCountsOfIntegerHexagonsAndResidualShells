import Mathlib

/-- The integer hexagon `𝓗(p,q) = {(i,j) ∈ ℤ² : -q ≤ i, j, i+j ≤ p}` (source, Section 2). -/
def hexagon (p q : ℕ) : Set (ℤ × ℤ) :=
  {z | -(q : ℤ) ≤ z.1 ∧ z.1 ≤ p ∧ -(q : ℤ) ≤ z.2 ∧ z.2 ≤ p ∧
       -(q : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p}

/-- The residual `R_{p,q}(i,j) = max{0, i-p, j-p, i+j-p, -q-i, -q-j, -q-i-j}`. -/
def resid (p q i j : ℤ) : ℤ :=
  max 0 (max (i - p) (max (j - p) (max (i + j - p) (max (-q - i) (max (-q - j) (-q - i - j))))))

/-- `C(p,q) = (p² + 4pq + q² + 3p + 3q + 2)/2`. -/
def hexC (p q : ℕ) : ℚ := ((p : ℚ) ^ 2 + 4 * p * q + (q : ℚ) ^ 2 + 3 * p + 3 * q + 2) / 2

def wishpool_target_prop : Prop :=
  ∀ p q : ℕ,
    ((hexagon p q).ncard : ℚ) = hexC p q ∧
    ((({z : ℤ × ℤ | resid p q z.1 z.2 = 0}).ncard : ℚ) = hexC p q) ∧
    ∀ r : ℕ, 1 ≤ r →
      (({z : ℤ × ℤ | resid p q z.1 z.2 = (r : ℤ)}).ncard : ℚ) = 3 * ((p : ℚ) + q) + 6 * r
