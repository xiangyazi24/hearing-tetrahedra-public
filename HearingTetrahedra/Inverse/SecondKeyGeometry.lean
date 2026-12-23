import HearingTetrahedra.Inverse.SecondKey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hadamard coordinates of four paired areas

The total area and the three contrasts of the opposite partitions of four areas, with the paired
products and the resultant denominators in these coordinates.  The first resultant is normalized
to one.
-/

noncomputable section

namespace HearingTetrahedra.Inverse

open TetraGram ActiveRow AreaNormals.PairedGram

/-- Total normalized area in Hadamard coordinates. -/
def hadamardS (A : Face → ℝ) : ℝ := A 0 + A 1 + A 2 + A 3
/-- First opposite-partition contrast. -/
def hadamardP (A : Face → ℝ) : ℝ := A 0 + A 1 - A 2 - A 3
/-- Second opposite-partition contrast. -/
def hadamardQ (A : Face → ℝ) : ℝ := A 0 + A 2 - A 1 - A 3
/-- Third opposite-partition contrast. -/
def hadamardR (A : Face → ℝ) : ℝ := A 0 + A 3 - A 1 - A 2

/-- The first Hadamard area product. -/
theorem hadamard_xprod (A : Face → ℝ) :
    xprod (hadamardS A) (hadamardP A) (hadamardQ A) (hadamardR A) = A 0 * A 1 := by
  dsimp [xprod, hadamardS, hadamardP, hadamardQ, hadamardR]
  ring

/-- The second Hadamard area product. -/
theorem hadamard_yprod (A : Face → ℝ) :
    yprod (hadamardS A) (hadamardP A) (hadamardQ A) (hadamardR A) = A 2 * A 3 := by
  dsimp [yprod, hadamardS, hadamardP, hadamardQ, hadamardR]
  ring

/-- The first Hadamard product when the fourth contrast is read on the second
shape. -/
theorem hadamard_xprod_second (A B : Face → ℝ)
    (hs : hadamardS A = hadamardS B) (hp : hadamardP A = hadamardP B)
    (hq : hadamardQ A = hadamardQ B) :
    xprod (hadamardS A) (hadamardP A) (hadamardQ A) (hadamardR B) = B 0 * B 1 := by
  rw [hs, hp, hq]
  exact hadamard_xprod B

/-- The second Hadamard product when the fourth contrast is read on the second
shape. -/
theorem hadamard_yprod_second (A B : Face → ℝ)
    (hs : hadamardS A = hadamardS B) (hp : hadamardP A = hadamardP B)
    (hq : hadamardQ A = hadamardQ B) :
    yprod (hadamardS A) (hadamardP A) (hadamardQ A) (hadamardR B) = B 2 * B 3 := by
  rw [hs, hp, hq]
  exact hadamard_yprod B

/-- The larger first-group denominator. -/
theorem hadamard_denom_plus (A : Face → ℝ) :
    denom (hadamardS A + hadamardP A) = (A 0 + A 1) ^ 2 - 1 := by
  dsimp [denom, hadamardS, hadamardP]
  ring

/-- The smaller first-group denominator. -/
theorem hadamard_denom_minus (A : Face → ℝ) :
    denom (hadamardS A - hadamardP A) = (A 2 + A 3) ^ 2 - 1 := by
  dsimp [denom, hadamardS, hadamardP]
  ring

end HearingTetrahedra.Inverse
