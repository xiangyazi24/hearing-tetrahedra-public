import HearingTetrahedra.InsertionGerm.PlaneReduction

/-!
# Lattice sums of the amplitude in codimension one

The sum of the values of a configuration over a complete lattice of codimension one is, up to every
power of the mesh, the mass of the hyperplane times the average of the one-dimensional Gaussian
summand in the normal direction.
-/

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.InsertionGerm

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I] {d : ℕ}

/-- The displacement of the normal coordinate by half of the total increment. -/
def normalShift (P : ℕ) (e : V) (ω : BridgeSpace V) : ℝ := ⟪pathTotal P ω, e⟫ / 2

/-- The total increment is measurable in each direction. -/
@[fun_prop]
theorem measurable_normalShift (P : ℕ) (e : V) : Measurable (normalShift (V := V) P e) := by
  have h (ω : BridgeSpace V) : normalShift P e ω =
      (∑ c, √(2 * P : ℝ) * total P ω c * ⟪stdOrthonormalBasis ℝ V c, e⟫) / 2 := by
    rw [normalShift, pathTotal, sum_inner]
    simp only [real_inner_smul_left]
  rw [show normalShift (V := V) P e = _ from funext h]
  fun_prop

/-- The one-dimensional summand depends measurably on the displacement. -/
theorem measurable_nearGauss (P t : ℝ) : Measurable fun y => nearGauss P y t := by
  unfold nearGauss
  fun_prop

/-- The Gaussian of the short path is measurable. -/
theorem measurable_pathGauss (P : ℕ) (t : ℝ) (z : V) :
    Measurable (pathGauss (V := V) P t z) := by
  have h (ω : BridgeSpace V) : pathGauss P t z ω = (√(1 - P * t ^ 2))⁻¹ ^ finrank ℝ V *
      Real.exp (-∑ c, ((√(1 - P * t ^ 2))⁻¹ * (coords z c -
        t / 2 * (√(2 * P : ℝ) * total P ω c))) ^ 2) := by
    rw [pathGauss, ← sum_sq_coords]
    congr 3
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← coords_pathTotal]
    simp only [coords, real_inner_smul_right, inner_sub_right]
  rw [show pathGauss (V := V) P t z = _ from funext h]
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- A shifted vector whose normal part controls it has a norm controlled by its normal part and the
shift. -/
theorem weighted_norm_sq_le {z T e : V} {t s A δ : ℝ} (he : ‖e‖ = 1) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hδA : δ * (A + 1) = 1 / 4) (hs : 1 ≤ s)
    (hz : ‖t • z‖ ^ 2 ≤ A * (⟪t • z, e⟫ ^ 2 + 1)) :
    δ * ‖t • z - (t / 2) • T‖ ^ 2 - (s * ⟪t • z - (t / 2) • T, e⟫) ^ 2 ≤
      1 / 2 + ‖T‖ ^ 2 * t ^ 2 / 4 := by
  have hTe : ⟪T, e⟫ ^ 2 ≤ ‖T‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm T e
    rw [he, mul_one] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  set q := ‖T‖ ^ 2 * t ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hTq : (t * ⟪T, e⟫) ^ 2 ≤ q := by
    rw [hq, mul_pow, mul_comm (t ^ 2)]
    exact mul_le_mul_of_nonneg_right hTe (sq_nonneg t)
  have h2 : ‖t • z - (t / 2) • T‖ ^ 2 ≤ 2 * ‖t • z‖ ^ 2 + q / 2 := by
    have h3 := parallelogram_law_with_norm ℝ (t • z) ((t / 2) • T)
    have h4 : ‖(t / 2) • T‖ ^ 2 = q / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hq]
      ring
    have h5 := sq_nonneg ‖t • z + (t / 2) • T‖
    linarith
  set y := ⟪t • z - (t / 2) • T, e⟫ with hy
  have h6 : ⟪t • z, e⟫ = y + t * ⟪T, e⟫ / 2 := by
    rw [hy, inner_sub_left, real_inner_smul_left T]
    ring
  have h7 : ⟪t • z, e⟫ ^ 2 ≤ 2 * y ^ 2 + q / 2 := by
    rw [h6]
    linarith [sq_nonneg (y - t * ⟪T, e⟫ / 2)]
  have h8 : ‖t • z - (t / 2) • T‖ ^ 2 ≤ (A + 1) * (4 * y ^ 2 + 2 + q) := by
    have h9 := mul_le_mul_of_nonneg_left h7 hA
    have h10 := sq_nonneg y
    have h11 := mul_nonneg hA hq0
    linarith
  have h12 := mul_le_mul_of_nonneg_left h8 hδ.le
  rw [← mul_assoc, hδA] at h12
  have h13 : y ^ 2 ≤ (s * y) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs)
  linarith

/-- **Summation over the complete lattice of codimension one.** -/
theorem exists_line_reduction (a : I → V) (θ : V) {b : Fin d → V} (hb : LinearIndependent ℝ b)
    (hdim : finrank ℝ V = d + 1) {e : V} (he : ‖e‖ = 1) (hbe : ∀ i, ⟪b i, e⟫ = 0) (M : ℕ)
    {A : ℝ} (hA : 0 ≤ A) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (K P N : ℕ) (S : I → ℕ)
      (r : Fin d → ℝ) (m : ℝ) (G : Finset (Fin d → ℤ)) (z : V), 0 < P → 0 < N →
        mesh N ≤ 1 / 2 → P * mesh N ^ 2 ≤ 1 / 4 →
          ‖mesh N • z‖ ^ 2 ≤ A * (⟪mesh N • z, e⟫ ^ 2 + 1) → 0 ≤ m →
            (∀ h : Fin d → ℤ, (∀ i, |mesh N * (h i + r i)| ≤ m) → h ∈ G) →
              |mesh N ^ (d + 1) * ∑ h ∈ G, configValue K a S θ P N
                (∑ i, (mesh N * (h i + r i)) • b i + mesh N • z) -
                  planeMass b * ∫ ω, (shortRecord K a S θ ω).toReal *
                    nearGauss P (⟪z, e⟫ - normalShift P e ω) (mesh N) ∂bridgeProb V| ≤
                C * (mesh N ^ M + Real.exp (-(c * m ^ 2))) := by
  obtain ⟨CW, hCW, hW⟩ := exists_weightData a θ
  set δ : ℝ := 1 / (4 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : δ * (A + 1) = 1 / 4 := by rw [hδ]; field_simp
  obtain ⟨C, c, hC, hc, hplane⟩ := exists_plane_sum hb hdim he hbe M hδ0
  refine ⟨C * Real.exp 1 * CW, c, by positivity, hc,
    fun K P N S r m G z hP hN ht hPt hz hm hG => ?_⟩
  obtain ⟨hfin, W, hvec, hweight⟩ := hW K P S hP
  set t := mesh N with htdef
  have ht0 : 0 < t := mesh_pos hN
  have hPt0 : 0 ≤ P * t ^ 2 := by positivity
  set s := (√(1 - P * t ^ 2))⁻¹ with hs
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr (by linarith),
      Real.sqrt_le_one.mpr (by linarith)⟩
  have hs2 : s ≤ 2 := by
    rw [hs, inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) two_pos]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hst : s * t ≤ 1 := by nlinarith
  let v : BridgeSpace V → V := fun ω => t • z - (t / 2) • pathTotal P ω
  let z' : (Fin d → ℤ) → V := fun h => ∑ i, (t * (h i + r i)) • b i + t • z
  have hgauss (h : Fin d → ℤ) (ω : BridgeSpace V) : pathGauss P t (z' h) ω =
      s ^ (d + 1) * Real.exp (-‖s • (∑ i, (t * (h i + r i)) • b i + v ω)‖ ^ 2) := by
    rw [pathGauss, hdim, ← hs]
    simp only [z', v]
    rw [add_sub_assoc]
  have hve (ω : BridgeSpace V) : s * ⟪v ω, e⟫ =
      scaledMesh P t * (⟪z, e⟫ - normalShift P e ω) := by
    simp only [v, scaledMesh, normalShift, inner_sub_left, real_inner_smul_left]
    rw [← hs]
    ring
  have hnear (ω : BridgeSpace V) : nearGauss P (⟪z, e⟫ - normalShift P e ω) t =
      s * t * Real.exp (-(s * ⟪v ω, e⟫) ^ 2) := by
    rw [hve, nearGauss, scaledMesh, ← hs, mul_comm s t]
  let E : BridgeSpace V → ℝ := fun ω => Real.exp (∑ c, W.vec ω c ^ 2 / 6)
  have hE1 (ω) : 1 ≤ E ω := Real.one_le_exp (Finset.sum_nonneg fun c _ => by positivity)
  let B : ℝ := C * Real.exp 1 * (t ^ M + Real.exp (-(c * m ^ 2)))
  have hB : 0 ≤ B := by positivity
  let φ : BridgeSpace V → ℝ := fun ω => t ^ (d + 1) * ∑ h ∈ G, pathGauss P t (z' h) ω -
    planeMass b * nearGauss P (⟪z, e⟫ - normalShift P e ω) t
  have hbound (ω) : |φ ω| ≤ B * E ω := by
    have h1 := hplane t ⟨ht0, ht⟩ s ⟨hs1, hs2⟩ r m G (v ω) hm hG
    have h2 : φ ω = s * t * ((s * t) ^ d * ∑ h ∈ G,
        Real.exp (-‖s • (∑ i, (t * (h i + r i)) • b i + v ω)‖ ^ 2) -
          planeMass b * Real.exp (-(s * ⟪v ω, e⟫) ^ 2)) := by
      simp only [φ, hnear, hgauss, ← Finset.mul_sum]
      ring
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hst).trans (h1.trans ?_)
    have h4 : δ * ‖v ω‖ ^ 2 - (s * ⟪v ω, e⟫) ^ 2 ≤ 1 + ∑ c, W.vec ω c ^ 2 / 6 := by
      have hT : ‖pathTotal P ω‖ ^ 2 * t ^ 2 = 2 * (P * t ^ 2) * ∑ c, W.vec ω c ^ 2 := by
        rw [norm_sq_pathTotal, hvec]
        ring
      have h3 : 0 ≤ ∑ c, W.vec ω c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h5 := weighted_norm_sq_le (T := pathTotal P ω) he ht0.le hA hδ0 hδA hs1 hz
      have h6 := mul_le_mul_of_nonneg_right hPt h3
      rw [← Finset.sum_div]
      rw [hT] at h5
      linarith
    have h17 : Real.exp (δ * ‖v ω‖ ^ 2 - (s * ⟪v ω, e⟫) ^ 2) ≤ Real.exp 1 * E ω := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr h4
    have h18 : 1 ≤ Real.exp 1 * E ω :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (hE1 ω)
    calc C * (t ^ M + Real.exp (-(c * m ^ 2)) *
          Real.exp (δ * ‖v ω‖ ^ 2 - (s * ⟪v ω, e⟫) ^ 2)) ≤
          C * (t ^ M * (Real.exp 1 * E ω) + Real.exp (-(c * m ^ 2)) * (Real.exp 1 * E ω)) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) h18
      _ = B * E ω := by simp only [B]; ring
  have hint (z : V) : Integrable (fun ω => W.weight ω * pathGauss P t z ω) (bridgeProb V) := by
    refine (W.integrable_mul (measurable_pathGauss P t z) (A := s ^ finrank ℝ V) (by positivity)
      fun ω => ?_).1
    rw [pathGauss, ← hs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.mpr
      (by simp only [neg_nonpos]; positivity)).trans (hE1 ω)) (by positivity)
  have hmnear : Measurable fun ω : BridgeSpace V =>
      nearGauss P (⟪z, e⟫ - normalShift P e ω) t :=
    (measurable_nearGauss P t).comp ((measurable_normalShift P e).const_sub _)
  have hint' : Integrable (fun ω => W.weight ω * nearGauss P (⟪z, e⟫ - normalShift P e ω) t)
      (bridgeProb V) := by
    refine (W.integrable_mul hmnear zero_le_one fun ω => ?_).1
    rw [hnear, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), one_mul]
    exact (mul_le_one₀ hst (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (by simp only [neg_nonpos]; positivity))).trans (hE1 ω)
  have hPN : P * mesh N ^ 2 ≤ 1 / 2 := by linarith
  have hw (ω) : (shortRecord K a S θ ω).toReal = W.weight ω := by rw [hweight]
  have hfinal : t ^ (d + 1) * ∑ h ∈ G, configValue K a S θ P N (z' h) -
      planeMass b * ∫ ω, (shortRecord K a S θ ω).toReal *
        nearGauss P (⟪z, e⟫ - normalShift P e ω) t ∂bridgeProb V =
          ∫ ω, W.weight ω * φ ω ∂bridgeProb V := by
    simp only [configValue_eq_integral a S θ hPN hfin, hw, ← htdef]
    rw [← integral_finsetSum _ fun h _ => hint (z' h), ← integral_const_mul,
      ← integral_const_mul, ←
      integral_sub ((integrable_finsetSum _ fun h _ => hint (z' h)).const_mul _)
        (hint'.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [φ, Finset.mul_sum, mul_sub]
    congr 1
    · exact Finset.sum_congr rfl fun h _ => by ring
    · ring
  have hφ : Measurable φ :=
    ((Finset.measurable_fun_sum _ fun h _ => measurable_pathGauss P t (z' h)).const_mul _).sub
      (hmnear.const_mul _)
  change |t ^ (d + 1) * ∑ h ∈ G, configValue K a S θ P N (z' h) - _| ≤ _
  rw [hfinal]
  refine (W.integrable_mul hφ hB hbound).2.trans (le_of_eq ?_)
  simp only [B]
  ring

end HearingTetrahedra.InsertionGerm
