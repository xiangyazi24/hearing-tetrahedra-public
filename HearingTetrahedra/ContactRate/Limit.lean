import HearingTetrahedra.ContactRate.GridOrbit
import HearingTetrahedra.ContactRate.LowerBound

/-! # Radius and contact power of the physical exponential moment

The grid moment is bounded above and below by the same exponential scale. The
power is selected by contacts of a maximizing row, including zero-weight
contacts.
-/

noncomputable section

namespace HearingTetrahedra.ContactRate

open TetraGram CumulativeOrders ContactTypes GridGaussian
open scoped BigOperators

/-- The two developments use identical physical outward coefficients. -/
theorem orbit_faceWeight_eq (v : Face → Point) : GridOrbit.faceWeight v = normalCoordinate v := by
  funext i r
  simp only [normalCoordinate,GridOrbit.faceWeight,steps,PiLp.smul_apply,smul_eq_mul]
  change (3 * volume v)⁻¹ * _ = _ / (3 * volume v)
  rw [div_eq_mul_inv,mul_comm]

/-- The exponential scale with its exact half-integer power. -/
def contactScale (v : Face → Point) (N : ℕ) : ℝ :=
  Real.exp ((N : ℝ) * Rigidity.cumulativeRadius v ^ 2) *
    (N : ℝ) ^ (((winningContactCount v : ℝ) + 1) / 2)

/-- The full mesh anchor sum is bounded by a fixed multiple of the physical
scale. The factor 24 counts chronological orders, not distinct vertices or
positive weights. -/
theorem physical_anchor_upper (v : Face → Point) (hv : AffineIndependent ℝ v) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N →
      (∑ t, Real.exp (energy (gridCoeff (N := N) (normalCoordinate v) t))) ≤
        A * contactScale v N := by
  classical
  obtain ⟨row,hrow⟩ := GridOrbit.physical_anchor_bound v
  obtain ⟨C,hC,hpart⟩ := physical_partitions_upper v hv
  refine ⟨24*C, by positivity, ?_⟩
  intro N hN
  let F (k : Fin 3) : ℝ := ∑ _u : Fin N, ∑ g ∈ gapSimplex N,
    Real.exp (gapExponent (normalizedPoints v k) (fun i => ((g i).val : ℝ)) N)
  have hf (k : Fin 3) : 0 ≤ F k := by
    apply Finset.sum_nonneg
    intro _ _
    exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hm (k : Fin 3) : F k ≤ ∑ j, F j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ k)
  have h3 : (∑ j, F j) ≤ C * (N : ℝ) * winningScale v N :=
    hpart N hN (fun _ => gapSimplex N) (fun _ _ h => (Finset.mem_filter.mp h).2)
  have h24 : (∑ π : Equiv.Perm Face, F (row π)) ≤ 24 * (∑ j, F j) := by
    calc
      _ ≤ ∑ _π : Equiv.Perm Face, ∑ j, F j :=
        Finset.sum_le_sum (fun π _ => hm (row π))
      _ = _ := by simp [number_of_orders,nsmul_eq_mul]
  have he : (N : ℝ) * winningScale v N = contactScale v N :=
    winningScale_exponent v hv (by exact_mod_cast hN)
  calc
    _ ≤ ∑ π : Equiv.Perm Face, F (row π) := by
      simpa only [orbit_faceWeight_eq,F] using hrow hN
    _ ≤ 24 * (∑ j, F j) := h24
    _ ≤ 24 * (C * (N : ℝ) * winningScale v N) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (24*C) * contactScale v N := by rw [← he]; ring

/-- Finite-grid estimate for every positive integer
circumference. Both constants are independent of the circumference. -/
theorem grid_contact_rate (v : Face → Point) (hv : AffineIndependent ℝ v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 0 < N →
      c * contactScale v N ≤ gridMoment N (normalCoordinate v) ∧
      gridMoment N (normalCoordinate v) ≤ C * contactScale v N := by
  obtain ⟨c,hc,hl⟩ := physical_grid_winning_lower v hv
  obtain ⟨C,hC,hu⟩ := physical_anchor_upper v hv
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN
  have he : (N : ℝ) * winningScale v N = contactScale v N :=
    winningScale_exponent v hv (by exact_mod_cast hN)
  refine ⟨by simpa only [he] using hl N hN,?_⟩
  exact (peak_upper (gridCoeff (N:=N) (normalCoordinate v)) Finset.univ).trans (hu N hN)

end HearingTetrahedra.ContactRate
