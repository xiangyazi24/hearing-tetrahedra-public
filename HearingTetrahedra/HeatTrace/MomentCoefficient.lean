import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniqueness of the coefficients of an expansion in half-integer powers, read at integer times. -/
open Filter
open scoped Topology
namespace HearingTetrahedra.BridgeCoefficient

/-- The observed moments at positive integer times, divided by their leading scale. -/
noncomputable def scaledBridge (R : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  let t : ℝ := (k : ℝ) + 1
  Real.exp (-(R ^ 2) * t) * M (k + 1) / (Real.sqrt t) ^ 5

/-- Remove the preceding coefficients in descending half-powers. -/
noncomputable def residual (u c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => u
  | j + 1 => fun k => Real.sqrt ((k : ℝ) + 1) * (residual u c j k - c j)

/-- The measured sequence has its specified half-power readings through order m. -/
def Through (u c : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j, j ≤ m → Tendsto (residual u c j) atTop (𝓝 (c j))

/-- A single sequence has unique readings through each proved remainder order. -/
theorem reading_unique {u c d : ℕ → ℝ} {m j : ℕ}
    (hc : Through u c m) (hd : Through u d m) (hj : j ≤ m) : c j = d j := by
  have hr : ∀ i, i ≤ m + 1 → residual u c i = residual u d i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hle : i ≤ m := Nat.le_of_succ_le_succ hi
      have he := ih (Nat.le_trans hle (Nat.le_succ m))
      have hlim := hc i hle
      rw [he] at hlim
      have hcoef : c i = d i := tendsto_nhds_unique hlim (hd i hle)
      funext k
      simp only [residual, he, hcoef]
  have hlim := hc j hj
  rw [hr j (Nat.le_trans hj (Nat.le_succ m))] at hlim
  exact tendsto_nhds_unique hlim (hd j hj)

end HearingTetrahedra.BridgeCoefficient
