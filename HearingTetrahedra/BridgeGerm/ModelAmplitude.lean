import HearingTetrahedra.BridgeGerm.GaussianScale
import HearingTetrahedra.BridgeGerm.WindowRecord
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The amplitude in terms of a short path

The local amplitude at given places of a long bridge is an integral over a path of fixed length.  The
places are replaced by places with the same short distances, and the length enters only through an
explicit density in the normalized total increment of the short path.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I : Type*} [Fintype I]

/-- Two families of places have the same distances up to the window length `K`, and the same order
at larger distances. -/
def SameWindows (K : ℕ) (T S : I → ℕ) : Prop := ∀ i j, T i + S j = T j + S i ∨
  (T i + K + 1 ≤ T j ∧ S i + K + 1 ≤ S j) ∨ (T j + K + 1 ≤ T i ∧ S j + K + 1 ≤ S i)

omit [Fintype I] in
/-- Overlaps depend only on short distances. -/
theorem SameWindows.overlap_eq {K : ℕ} {T S : I → ℕ} (h : SameWindows K T S) (i j : I) {u v : ℝ}
    (hu : -K ≤ u ∧ u ≤ 1) (hv : -K ≤ v ∧ v ≤ 1) :
    overlap (T i) u (T j) v = overlap (S i) u (S j) v := by
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hsep {A B : ℝ} (hAB : A + K + 1 ≤ B) : overlap A u B v = 0 :=
    overlap_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
  have hsep' {A B : ℝ} (hAB : B + K + 1 ≤ A) : overlap A u B v = 0 := by
    rw [overlap_comm]
    exact overlap_eq_zero (by linarith) (by linarith) (by linarith) (by linarith)
  rcases h i j with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1 : (T i : ℝ) + S j = T j + S i := by exact_mod_cast h
    have h2 : overlap (T i) u (T j) v = overlap (S i + (T i - S i)) u (S j + (T i - S i)) v := by
      congr 1 <;> linarith
    rw [h2]
    generalize (T i : ℝ) - S i = c
    simp only [overlap]
    rw [show (S i : ℝ) + c + u = S i + u + c by ring, show (S j : ℝ) + c + v = S j + v + c by ring,
      min_add_add_right, min_add_add_right, min_add_add_right, min_add_add_right]
    ring
  · rw [hsep (by exact_mod_cast h1), hsep (by exact_mod_cast h2)]
  · rw [hsep' (by exact_mod_cast h1), hsep' (by exact_mod_cast h2)]

/-- The increment of the drift on a window, from the values of the path at the places. -/
def meanShift (a : I → V) (T : I → ℕ) (i : I) (u : ℝ) : ℝ :=
  ∑ j, 2 * (min (T j : ℝ) (T i + u) - min (T j : ℝ) (T i)) * ⟪a j, a i⟫

omit [FiniteDimensional ℝ V] in
/-- The drift depends only on short distances. -/
theorem SameWindows.meanShift_eq {K : ℕ} {T S : I → ℕ} (h : SameWindows K T S) (a : I → V) (i : I)
    {u : ℝ} (hu : -K ≤ u ∧ u ≤ 1) : meanShift a T i u = meanShift a S i u := by
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hsep {A B : ℝ} (hAB : A + K + 1 ≤ B) : min B (A + u) - min B A = u := by
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  have hsep' {A B : ℝ} (hAB : B + K + 1 ≤ A) : min B (A + u) - min B A = 0 := by
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  rcases h i j with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1 : (T i : ℝ) + S j = T j + S i := by exact_mod_cast h
    have h2 : (T j : ℝ) = S j + (T i - S i) := by linarith
    have h3 : (T i : ℝ) = S i + (T i - S i) := by linarith
    have h4 : (T i : ℝ) + u = S i + u + (T i - S i) := by linarith
    rw [h4, h2]
    conv_lhs => rw [show min ((S j : ℝ) + (T i - S i)) (T i) =
      min ((S j : ℝ) + (T i - S i)) (S i + (T i - S i)) by rw [← h3]]
    rw [min_add_add_right, min_add_add_right]
    ring
  · rw [hsep (by exact_mod_cast h1), hsep (by exact_mod_cast h2)]
  · rw [hsep' (by exact_mod_cast h1), hsep' (by exact_mod_cast h2)]

/-- The normalized total increments of the path of length `P` along an orthonormal basis. -/
def totalVector (P : ℕ) (c : Fin (Module.finrank ℝ V)) : TimeSpace V :=
  (√(2 * P : ℝ))⁻¹ • increment P 0 (stdOrthonormalBasis ℝ V c)

/-- The normalized total increments are orthonormal. -/
theorem orthonormal_totalVector {P : ℕ} (hP : 0 < P) :
    Orthonormal ℝ (totalVector (V := V) P) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  rw [orthonormal_iff_ite]
  intro c d
  have h1 := orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ V).orthonormal c d
  rw [totalVector, totalVector, real_inner_smul_left, real_inner_smul_right,
    inner_increment hP0.le le_rfl hP0.le le_rfl, h1, min_self, min_self, min_eq_right hP0.le,
    min_eq_left hP0.le]
  have h2 : (√(2 * P : ℝ))⁻¹ * (√(2 * P : ℝ))⁻¹ = (2 * P : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  split_ifs
  · rw [← mul_assoc, h2]
    field_simp
    ring
  · simp

/-- The increment of the short path on a window. -/
def shortIncrement (K : ℕ) (a : I → V) (S : I → ℕ) (i : I) (p : Fin (K + 1) × UnitTime) :
    TimeSpace V := increment (S i + offset K p) (S i) (a i)

omit [Fintype I] in
/-- The components of the window increments along the total increments. -/
theorem inner_totalVector {K P : ℕ} (a : I → V) {S : I → ℕ} {i : I} (hS : K ≤ S i ∧ S i < P)
    (c : Fin (Module.finrank ℝ V)) (p : Fin (K + 1) × UnitTime) :
    ⟪totalVector P c, shortIncrement K a S i p⟫ =
      (√(2 * P : ℝ))⁻¹ * (2 * offset K p * ⟪stdOrthonormalBasis ℝ V c, a i⟫) := by
  have h1 : (K : ℝ) ≤ S i := by exact_mod_cast hS.1
  have h2 : (S i : ℝ) + 1 ≤ P := by exact_mod_cast hS.2
  have h3 := offset_bounds p
  have h4 : (0 : ℝ) ≤ S i := Nat.cast_nonneg _
  rw [totalVector, shortIncrement, real_inner_smul_left, inner_increment (by linarith) le_rfl
    (by linarith) h4, min_eq_right (by linarith), min_eq_right (by linarith),
    min_eq_left (by linarith), min_eq_left h4]
  ring

/-- The path on the windows of the short path, with the drift of the places and a constant
drift. -/
def shortPath (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (ω : BridgeSpace V) (i : I)
    (p : Fin (K + 1) × UnitTime) : ℝ :=
  noise (timeBasis V) (shortIncrement K a S i p) ω + meanShift a S i (offset K p) +
    2 * offset K p * ⟪θ, a i⟫

/-- The product of the window records of the short path. -/
def shortRecord (K : ℕ) (a : I → V) (S : I → ℕ) (θ : V) (ω : BridgeSpace V) : ℝ≥0∞ :=
  ∏ i, windowRecord K (shortPath K a S θ ω i)

/-- The drift of the window increments of the long bridge. -/
theorem inner_score_windowVector {K N : ℕ} (a : I → V) {T : I → ℕ} (hN : 0 < N)
    (hT : ∀ i, K ≤ T i ∧ T i < N) (i : I) (p : Fin (K + 1) × UnitTime) :
    ⟪score N a T, windowVector K N a T i p⟫ = meanShift a T i (offset K p) +
      2 * offset K p * ⟪-((N : ℝ)⁻¹ • ∑ j, (T j : ℝ) • a j), a i⟫ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hTi (i : I) : (T i : ℝ) ∈ Set.Icc (0 : ℝ) N ∧
      (T i : ℝ) + offset K p ∈ Set.Icc (0 : ℝ) N := by
    have h1 : (K : ℝ) ≤ T i := by exact_mod_cast (hT i).1
    have h2 : (T i : ℝ) + 1 ≤ N := by exact_mod_cast (hT i).2
    have h3 := offset_bounds p
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h2 : ⟪-((N : ℝ)⁻¹ • ∑ j, (T j : ℝ) • a j), a i⟫ =
      ∑ j, -((N : ℝ)⁻¹ * ((T j : ℝ) * ⟪a j, a i⟫)) := by
    rw [inner_neg_left, real_inner_smul_left, sum_inner, Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [real_inner_smul_left]
  rw [h2, score, sum_inner, meanShift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [windowVector, inner_sub_right, inner_pathVector hN0 (hTi j).1 (hTi i).2,
    inner_pathVector hN0 (hTi j).1 (hTi i).1]
  field_simp
  ring

/-- Inner products after shrinking the components along an orthonormal family. -/
theorem inner_shrunk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : ℕ}
    {e : Fin D → H} (he : Orthonormal ℝ e) (r : ℝ) (x y : H) :
    ⟪x - ∑ c, (r * ⟪e c, x⟫) • e c, y - ∑ c, (r * ⟪e c, y⟫) • e c⟫ =
      ⟪x, y⟫ - (1 - (1 - r) ^ 2) * ∑ c, ⟪e c, x⟫ * ⟪e c, y⟫ := by
  have h1 : ⟪∑ c, (r * ⟪e c, x⟫) • e c, ∑ c, (r * ⟪e c, y⟫) • e c⟫ =
      r ^ 2 * ∑ c, ⟪e c, x⟫ * ⟪e c, y⟫ := by
    rw [he.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [conj_trivial]
    ring
  have h2 : ⟪x, ∑ c, (r * ⟪e c, y⟫) • e c⟫ = r * ∑ c, ⟪e c, x⟫ * ⟪e c, y⟫ := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_right, real_inner_comm (e c) x]
    ring
  have h3 : ⟪∑ c, (r * ⟪e c, x⟫) • e c, y⟫ = r * ∑ c, ⟪e c, x⟫ * ⟪e c, y⟫ := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_smul_left]
    ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
  ring

omit [Fintype I] in
/-- The part of the covariance along the total increments. -/
theorem sum_inner_totalVector {K P : ℕ} (hP : 0 < P) (a : I → V) {S : I → ℕ}
    (hS : ∀ i, K ≤ S i ∧ S i < P) (i j : I) (p r : Fin (K + 1) × UnitTime) :
    ∑ c, ⟪totalVector P c, shortIncrement K a S i p⟫ *
      ⟪totalVector P c, shortIncrement K a S j r⟫ =
        2 * offset K p * offset K r / P * ⟪a i, a j⟫ := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  rw [← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner (a i) (a j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_totalVector a (hS i), inner_totalVector a (hS j),
    real_inner_comm (stdOrthonormalBasis ℝ V c) (a i)]
  have h4 : (√(2 * P : ℝ))⁻¹ * (√(2 * P : ℝ))⁻¹ = (2 * P : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc _ = (√(2 * P : ℝ))⁻¹ * (√(2 * P : ℝ))⁻¹ * (4 * offset K p * offset K r *
        (⟪stdOrthonormalBasis ℝ V c, a i⟫ * ⟪stdOrthonormalBasis ℝ V c, a j⟫)) := by ring
    _ = _ := by
      rw [h4]
      field_simp
      ring

omit [Fintype I] in
/-- The covariance of the window increments of the long bridge. -/
theorem windowVector_gram {K N P : ℕ} (a : I → V) {T S : I → ℕ} (hPN : P < N) (hP : 0 < P)
    (hT : ∀ i, K ≤ T i ∧ T i < N) (hS : ∀ i, K ≤ S i ∧ S i < P) (h : SameWindows K T S)
    (i j : I) (p r : Fin (K + 1) × UnitTime) :
    ⟪windowVector K N a T i p, windowVector K N a T j r⟫ =
      ⟪shortIncrement K a S i p - ∑ c, ((1 - √(1 - P / N : ℝ)) *
          ⟪totalVector P c, shortIncrement K a S i p⟫) • totalVector P c,
        shortIncrement K a S j r - ∑ c, ((1 - √(1 - P / N : ℝ)) *
          ⟪totalVector P c, shortIncrement K a S j r⟫) • totalVector P c⟫ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hP.trans hPN
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hTi (i : I) (p : Fin (K + 1) × UnitTime) : (T i : ℝ) ∈ Set.Icc (0 : ℝ) N ∧
      (T i : ℝ) + offset K p ∈ Set.Icc (0 : ℝ) N := by
    have h1 : (K : ℝ) ≤ T i := by exact_mod_cast (hT i).1
    have h2 : (T i : ℝ) + 1 ≤ N := by exact_mod_cast (hT i).2
    have h3 := offset_bounds p
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hSi (i : I) (p : Fin (K + 1) × UnitTime) : (0 : ℝ) ≤ S i ∧ (0 : ℝ) ≤ S i + offset K p := by
    have h1 : (K : ℝ) ≤ S i := by exact_mod_cast (hS i).1
    have h3 := offset_bounds p
    exact ⟨by linarith, by linarith⟩
  have hl : (P / N : ℝ) < 1 := (div_lt_one hN0).mpr (by exact_mod_cast hPN)
  have hsq : √(1 - P / N : ℝ) ^ 2 = 1 - P / N := Real.sq_sqrt (by linarith)
  have h6 : ⟪shortIncrement K a S i p, shortIncrement K a S j r⟫ =
      2 * overlap (S i) (offset K p) (S j) (offset K r) * ⟪a i, a j⟫ :=
    inner_increment_increment (hSi i p).1 (hSi i p).2 (hSi j r).1 (hSi j r).2 _ _
  rw [inner_shrunk (orthonormal_totalVector hP), sum_inner_totalVector hP a hS, h6, sub_sub_cancel,
    hsq, windowVector, windowVector, inner_pathVector_increments hN0 (hTi i p).1 (hTi i p).2
      (hTi j r).1 (hTi j r).2, h.overlap_eq i j (offset_bounds p) (offset_bounds r)]
  field_simp
  ring

/-- A change of the covariance and of the mean of a Gaussian family. -/
theorem lintegral_change_family {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {κ : Type*} [Countable κ] {D : ℕ} {e : Fin D → H}
    (he : Orthonormal ℝ e) {l : ℝ} (hl : l < 1) (μ : Fin D → ℝ) {w k : κ → H}
    (hgram : ∀ s r, ⟪w s, w r⟫ = ⟪k s - ∑ c, ((1 - √(1 - l)) * ⟪e c, k s⟫) • e c,
      k r - ∑ c, ((1 - √(1 - l)) * ⟪e c, k r⟫) • e c⟫) {n m : κ → ℝ}
    (hmean : ∀ s, n s = m s + ∑ c, μ c * ⟪e c, k s⟫) {G : (κ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (fun s => noise b (w s) ω + n s) ∂coordLaw ι =
      ∫⁻ ω, ENNReal.ofReal (∏ c, tiltDensity l (μ c) (noise b (e c) ω)) *
        G (fun s => noise b (k s) ω + m s) ∂coordLaw ι := by
  have h1 := lintegral_noise_family_eq b b w _ hgram (F := fun y => G fun s => y s + n s)
    (hG.comp (by fun_prop))
  have h2 := lintegral_scale_noise b he hl μ k (F := fun y => G fun s => y s + m s)
    (hG.comp (by fun_prop))
  refine h1.trans (Eq.trans (lintegral_congr fun ω => ?_) h2)
  congr 1
  funext s
  rw [hmean]
  ring

/-- **The amplitude in terms of the short path.** -/
theorem localAmplitude_eq_shortRecord {K N P : ℕ} (a : I → V) {T S : I → ℕ} (hPN : P < N)
    (hP : 0 < P) (hT : ∀ i, K ≤ T i ∧ T i < N) (hS : ∀ i, K ≤ S i ∧ S i < P)
    (h : SameWindows K T S) {θ δ : V} (hθ : -((N : ℝ)⁻¹ • ∑ j, (T j : ℝ) • a j) = θ + δ) :
    localAmplitude K N a T = ∫⁻ ω, ENNReal.ofReal (∏ c, tiltDensity (P / N)
      (√(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, δ⟫)
        (noise (timeBasis V) (totalVector P c) ω)) * shortRecord K a S θ ω ∂bridgeProb V := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hP.trans hPN
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hl : (P / N : ℝ) < 1 := (div_lt_one hN0).mpr (by exact_mod_cast hPN)
  let μ : Fin (Module.finrank ℝ V) → ℝ :=
    fun c => √(2 * P : ℝ) * ⟪stdOrthonormalBasis ℝ V c, δ⟫
  have hshift (i : I) (p : Fin (K + 1) × UnitTime) :
      ∑ c, μ c * ⟪totalVector P c, shortIncrement K a S i p⟫ = 2 * offset K p * ⟪δ, a i⟫ := by
    have hq0 : √(2 * P : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner δ (a i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_totalVector a (hS i), real_inner_comm (stdOrthonormalBasis ℝ V c) δ]
    simp only [μ]
    field_simp
  have hG : Measurable fun y : I × (Fin (K + 1) × UnitTime) → ℝ =>
      ∏ i, windowRecord K fun p => y (i, p) := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (by fun_prop)
  have h1 := lintegral_change_family (timeBasis V)
    (w := fun s : I × (Fin (K + 1) × UnitTime) => windowVector K N a T s.1 s.2)
    (k := fun s => shortIncrement K a S s.1 s.2) (orthonormal_totalVector (V := V) hP) hl μ
    (fun s r => windowVector_gram a hPN hP hT hS h s.1 r.1 s.2 r.2)
    (n := fun s => ⟪score N a T, windowVector K N a T s.1 s.2⟫)
    (m := fun s => meanShift a S s.1 (offset K s.2) + 2 * offset K s.2 * ⟪θ, a s.1⟫)
    (fun s => by
      rw [hshift, inner_score_windowVector a (hP.trans hPN) hT, hθ, inner_add_left,
        h.meanShift_eq a s.1 (offset_bounds s.2)]
      ring) hG
  refine h1.trans (lintegral_congr fun ω => ?_)
  rw [shortRecord]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg _ (funext fun p =>
    (add_assoc _ _ _).symm))

end HearingTetrahedra.BridgeGerm
