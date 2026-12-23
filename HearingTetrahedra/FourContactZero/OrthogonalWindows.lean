import HearingTetrahedra.BridgeGerm.ConfigExpansion

/-!
# The amplitude at places with orthogonal coincident labels

The short distances of two labels enter the covariance and the drift of the window increments only through
the inner product of their directions.  Labels with orthogonal directions may therefore be moved through
one another without changing the amplitude as a function of the displacement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.FourContactZero

open BridgeGerm BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type*}

/-- Two families of places have the same windows for every pair of labels whose directions are not
orthogonal. -/
def SameCoupledWindows (K : ℕ) (a : I → V) (T S : I → ℕ) : Prop :=
  ∀ i j, ⟪a i, a j⟫ = 0 ∨ SameWindows K ![T i, T j] ![S i, S j]

/-- Separation in the same order gives the same windows for a pair. -/
theorem sameWindows_pair_of_separated {K t t' s s' : ℕ}
    (h : (t + K + 1 ≤ t' ∧ s + K + 1 ≤ s') ∨ (t' + K + 1 ≤ t ∧ s' + K + 1 ≤ s)) :
    SameWindows K ![t, t'] ![s, s'] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The drift of a window depends only on the coupled short distances. -/
theorem SameCoupledWindows.meanShift_eq [Fintype I] {K : ℕ} {a : I → V} {T S : I → ℕ}
    (h : SameCoupledWindows K a T S) (i : I) {u : ℝ} (hu : -K ≤ u ∧ u ≤ 1) :
    meanShift a T i u = meanShift a S i u := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j i with h | h
  · rw [h, mul_zero, mul_zero]
  · have h1 := h.meanShift_eq (![1, 0] : Fin 2 → ℝ) 1 hu
    have h2 := h.meanShift_eq (![1, 1] : Fin 2 → ℝ) 1 hu
    simp only [meanShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, inner_zero_right, mul_zero, add_zero] at h1 h2
    have h3 : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by simp
    rw [h3] at h2
    simp only [mul_one] at h2
    have h4 : min (T i : ℝ) (T i + u) - min (T i : ℝ) (T i) =
        min (S i : ℝ) (S i + u) - min (S i : ℝ) (S i) := by
      rw [min_self, min_self]
      rcases le_total 0 u with hu | hu
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        ring
    congr 1
    linarith

variable [FiniteDimensional ℝ V]

/-- The covariance of the window increments of the long bridge, for coupled short distances. -/
theorem windowVector_gram_of_coupled {K N P : ℕ} (a : I → V) {T S : I → ℕ} (hPN : P < N) (hP : 0 < P)
    (hT : ∀ i, K ≤ T i ∧ T i < N) (hS : ∀ i, K ≤ S i ∧ S i < P) (h : SameCoupledWindows K a T S)
    (i j : I) (p r : Fin (K + 1) × UnitTime) :
    ⟪windowVector K N a T i p, windowVector K N a T j r⟫ =
      ⟪shortIncrement K a S i p - ∑ c, ((1 - √(1 - P / N : ℝ)) *
          ⟪totalVector P c, shortIncrement K a S i p⟫) • totalVector P c,
        shortIncrement K a S j r - ∑ c, ((1 - √(1 - P / N : ℝ)) *
          ⟪totalVector P c, shortIncrement K a S j r⟫) • totalVector P c⟫ := by
  rcases h i j with h | h
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hP.trans hPN
    have hTi (i : I) (p : Fin (K + 1) × UnitTime) : (T i : ℝ) ∈ Set.Icc (0 : ℝ) N ∧
        (T i : ℝ) + offset K p ∈ Set.Icc (0 : ℝ) N := by
      have h1 : (K : ℝ) ≤ T i := by exact_mod_cast (hT i).1
      have h2 : (T i : ℝ) + 1 ≤ N := by exact_mod_cast (hT i).2
      have h3 := offset_bounds p
      have h4 : (0 : ℝ) ≤ K := K.cast_nonneg
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hSi (i : I) (p : Fin (K + 1) × UnitTime) : (0 : ℝ) ≤ S i ∧ (0 : ℝ) ≤ S i + offset K p := by
      have h1 : (K : ℝ) ≤ S i := by exact_mod_cast (hS i).1
      have h3 := offset_bounds p
      have h4 : (0 : ℝ) ≤ K := K.cast_nonneg
      exact ⟨by linarith, by linarith⟩
    have h6 : ⟪shortIncrement K a S i p, shortIncrement K a S j r⟫ =
        2 * overlap (S i) (offset K p) (S j) (offset K r) * ⟪a i, a j⟫ :=
      inner_increment_increment (hSi i p).1 (hSi i p).2 (hSi j r).1 (hSi j r).2 _ _
    rw [inner_shrunk (orthonormal_totalVector hP), sum_inner_totalVector hP a hS, h6, windowVector,
      windowVector, inner_pathVector_increments hN0 (hTi i p).1 (hTi i p).2 (hTi j r).1 (hTi j r).2, h]
    ring
  · have hT' (l : Fin 2) : K ≤ (![T i, T j] : Fin 2 → ℕ) l ∧ (![T i, T j] : Fin 2 → ℕ) l < N := by
      fin_cases l
      · exact hT i
      · exact hT j
    have hS' (l : Fin 2) : K ≤ (![S i, S j] : Fin 2 → ℕ) l ∧ (![S i, S j] : Fin 2 → ℕ) l < P := by
      fin_cases l
      · exact hS i
      · exact hS j
    exact windowVector_gram ![a i, a j] hPN hP hT' hS' h 0 1 p r

variable [Fintype I]

/-- **The amplitude at coupled places.**  The amplitude in the long bridge is the amplitude of one
reference path at the displacement of the drift. -/
theorem localAmplitude_eq_shortAmplitude {K N P : ℕ} (a : I → V) {T S : I → ℕ} (hPN : P < N)
    (hP : 0 < P) (hT : ∀ i, K ≤ T i ∧ T i < N) (hS : ∀ i, K ≤ S i ∧ S i < P)
    (h : SameCoupledWindows K a T S) {θ δ : V}
    (hθ : -((N : ℝ)⁻¹ • ∑ j, (T j : ℝ) • a j) = θ + δ) :
    localAmplitude K N a T = shortAmplitude K a S θ P N δ := by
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
    (fun s r => windowVector_gram_of_coupled a hPN hP hT hS h s.1 r.1 s.2 r.2)
    (n := fun s => ⟪score N a T, windowVector K N a T s.1 s.2⟫)
    (m := fun s => meanShift a S s.1 (offset K s.2) + 2 * offset K s.2 * ⟪θ, a s.1⟫)
    (fun s => by
      rw [hshift, inner_score_windowVector a (hP.trans hPN) hT, hθ, inner_add_left,
        h.meanShift_eq s.1 (offset_bounds s.2)]
      ring) hG
  refine h1.trans (lintegral_congr fun ω => ?_)
  rw [shortRecord]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg _ (funext fun p =>
    (add_assoc _ _ _).symm))

end HearingTetrahedra.FourContactZero
