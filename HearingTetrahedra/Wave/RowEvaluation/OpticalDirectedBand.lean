import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedMetric
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.RowEvaluation.BandFamily
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The two directed families of an optical band

A straight family of closed rays together with its reverse is a directed band, when the family
has Cartesian coordinates around every interior point, its interior members follow the image law
and are transversal, and the composite motions of both directions reverse the orientation.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L width : ℝ} {x : ℝ → Path}

/-- The image law holds for the reversed ray. -/
theorem followsImageLaw_reversePath {y : Path} (h : FollowsImageLaw v y) :
    FollowsImageLaw v (reversePath y) := by
  intro t
  obtain ⟨M, hM, δ, hδ, h1⟩ := h (-t)
  refine ⟨M⁻¹, inv_mem hM, δ, hδ, fun s hs u hu => ?_⟩
  have h2 := h1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (-s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [neg_sub_neg] at h2
  change dist (y (-s)) (M.symm (y (-u))) = u - s
  rw [← h2, ← M.dist_map, M.apply_symm_apply, dist_comm]

/-- The reverse of a transversal ray is transversal. -/
theorem transversal_reversePath {y : Path} (h : Transversal v y) :
    Transversal v (reversePath y) := by
  intro a b hab
  obtain ⟨s, hs, h1⟩ := h (-b) (-a) (neg_lt_neg hab)
  refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun k => ?_⟩
  change 0 < bary v k (y (- -s))
  rw [neg_neg]
  exact h1 k

private theorem bandRay_of_transversal {y : Path} (h1 : LipschitzWith 1 y)
    (h2 : FollowsImageLaw v y) (h3 : Transversal v y) : BandRay v y := by
  refine ⟨h1, h2, fun t => ?_⟩
  refine frequently_iff.mpr fun {U} hU => ?_
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨s, hs, h4⟩ := h3 t (t + b) (lt_add_of_pos_right t hb)
  refine ⟨s - t, hsub ⟨sub_pos.mpr hs.1, by linarith [hs.2]⟩, fun k => ?_⟩
  rw [add_sub_cancel]
  exact h4 k

/-- **The directed band of an optical family.** -/
theorem directedBand_optical (width_pos : 0 < width) (hx : ContinuousOn x (Icc 0 width))
    (hrays : ∀ s ∈ Icc 0 width, x s ∈ rays v L)
    (hlaw : ∀ s ∈ Ioo 0 width, FollowsImageLaw v (x s))
    (htr : ∀ s ∈ Ioo 0 width, Transversal v (x s))
    (hfull : ∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, x s₀ t₀ ∈ tetrahedronInterior v →
      ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
          x s t = x s₀ t₀ + (t - t₀) • d + (s - s₀) • n)
    (injective : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, x t ∈ range (timeShift (x s)) → s = t)
    (disjoint : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width,
      reversePath (x t) ∉ range (timeShift (x s)))
    (primitive : ∀ s ∈ Icc 0 width, ∀ c, timeShift (x s) c = x s → ∃ k : ℤ, c = (k : ℝ) * L)
    (odd : ∀ d : Fin 2, ∀ s ∈ Ioo 0 width, ∀ (θ : ℝ) (n : ℕ) (τ : ℕ → ℝ) (e : ℕ → Point)
      (M : ℕ → Point ≃ᵃⁱ[ℝ] Point) (c : ℕ → Point),
      Unfolding v (timeShift (directedFamily x d s) θ) L n τ e M c →
        LinearMap.det ((holonomy M n).linearIsometryEquiv.toLinearEquiv :
          Point →ₗ[ℝ] Point) = -1) :
    DirectedBand v L width (fun d => directedFamily x d) := by
  have h0 (s : ℝ) : directedFamily x 0 s = x s := if_pos rfl
  have h1 (s : ℝ) : directedFamily x 1 s = reversePath (x s) := if_neg one_ne_zero
  have hf0 : directedFamily x 0 = x := funext h0
  have hf1 : directedFamily x 1 = fun s => reversePath (x s) := funext h1
  have hrev : ∀ s ∈ Icc 0 width, reversePath (x s) ∈ rays v L := fun s hs =>
    periodicRay_reversePath (hrays s hs)
  have hshift (s c : ℝ) (s' : ℝ) (h : ∀ u, x s (u + c) = x s' u) : x s' ∈ range (timeShift (x s)) :=
    ⟨c, ContinuousMap.ext h⟩
  have hsame : ∀ s ∈ Icc 0 width, ∀ s' ∈ Icc 0 width, ∀ c : ℝ, (∀ u, x s (u + c) = x s' u) →
      s = s' ∧ ∃ k : ℤ, c = (k : ℝ) * L := by
    intro s hs s' hs' c h
    have h2 := injective s hs s' hs' (hshift s c s' h)
    subst h2
    exact ⟨rfl, primitive s hs c (ContinuousMap.ext h)⟩
  refine ⟨width_pos, fun d => ?_, fun d s hs => ?_, fun d s hs => ?_, fun d => ?_, ?_, odd⟩
  · rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rwa [hf0]
    · rw [hf1]
      exact (ContinuousMap.continuous_precomp
        (⟨fun u => -u, continuous_neg⟩ : C(ℝ, ℝ))).comp_continuousOn hx
  · rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [h0]
      exact hrays s hs
    · rw [h1]
      exact hrev s hs
  · have hs' := Ioo_subset_Icc_self hs
    have hlip := lipschitz_of_periodicRay (hrays s hs')
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [h0]
      exact bandRay_of_transversal hlip (hlaw s hs) (htr s hs)
    · rw [h1]
      exact bandRay_of_transversal (lipschitz_reversePath hlip)
        (followsImageLaw_reversePath (hlaw s hs)) (transversal_reversePath (htr s hs))
  · intro s₀ hs₀ t₀ hin
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [hf0] at hin ⊢
      exact hfull s₀ hs₀ t₀ hin
    rw [hf1] at hin ⊢
    obtain ⟨n, e, τ, δ, hn, he, hne, hτ, hδ, h⟩ := hfull s₀ hs₀ (-t₀) hin
    refine ⟨n, -e, τ, δ, hn, by rwa [norm_neg], by rw [inner_neg_right, hne, neg_zero], hτ, hδ,
      fun s hs hss t ht => ?_⟩
    change x s (-t) = x s₀ (-t₀) + (t - t₀) • -e + (s - s₀) • n
    rw [h s hs hss (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, smul_neg, ← neg_smul]
    congr 3
    ring
  · intro i j s hs s' hs' θ h
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [h0, h1] at h
    · exact ⟨rfl, hsame s hs s' hs' θ h⟩
    · exact absurd ⟨θ, ContinuousMap.ext h⟩ (disjoint s hs s' hs')
    · refine absurd ?_ (disjoint s' hs' s hs)
      refine ⟨-θ, ContinuousMap.ext fun u => ?_⟩
      have h2 := h (u - θ)
      change x s (-(u - θ + θ)) = x s' (u - θ) at h2
      rw [sub_add_cancel] at h2
      change x s' (u + -θ) = x s (-u)
      rw [← sub_eq_add_neg]
      exact h2.symm
    · have h2 : ∀ u, x s (u + -θ) = x s' u := fun u => by
        have h3 := h (-u)
        change x s (-(-u + θ)) = x s' (- -u) at h3
        rwa [neg_add, neg_neg] at h3
      obtain ⟨h3, k, hk⟩ := hsame s hs s' hs' (-θ) h2
      refine ⟨rfl, h3, -k, ?_⟩
      push_cast
      linarith

end HearingTetrahedra.Wave.RowEvaluation
