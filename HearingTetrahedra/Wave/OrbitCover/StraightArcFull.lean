import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.OrbitCover.OpticalBandContinuation
import HearingTetrahedra.Wave.OrbitCover.StraightArcBand

/-!
# Cartesian coordinates of a straight band

Around every interior point of a straight band whose interior members follow the image law, the
time and the transverse arclength are Cartesian coordinates.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L width : ℝ} {z : ℝ → Path}

/-- A ray with the image law is straight as long as it stays inside the tetrahedron. -/
theorem line_of_inside (hv : AffineIndependent ℝ v) {y : Path} (hy : PeriodicRay v L y)
    (hlaw : FollowsImageLaw v y) {a b t : ℝ} (ht : t ∈ Icc a b)
    (hin : ∀ s ∈ Icc a b, y s ∈ tetrahedronInterior v) :
    ∃ p : Point, ∀ s ∈ Icc a b, y s = y t + (s - t) • p := by
  have hoff : ∀ s ∈ Icc a b, y s ∈ offFaces v (∅ : Finset Face) := fun s hs k _ =>
    (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mp (hin s hs) k
  obtain ⟨p, -, ε, hε, hp⟩ := exists_left_germ hy hlaw a
  have hline : ∀ s ∈ Icc a b, y s = y a + (s - a) • p := by
    intro s hs
    obtain ⟨N, hN, h1, -⟩ := exists_straight_motion hy hlaw hs.1
      (fun u hu => hoff u ⟨hu.1, hu.2.trans hs.2⟩) hε hp
    have h2 : N = 1 := by
      have h3 : contactGroup v ∅ = ⊥ := by simp [contactGroup]
      rw [h3, Subgroup.mem_bot] at hN
      exact hN
    rw [h2] at h1
    exact h1
  refine ⟨p, fun s hs => ?_⟩
  rw [hline s hs, hline t ht]
  module

/-- **The full straight band.** Straightness holds at every interior time, with the phase of the
family. -/
theorem full_straight_band (hv : AffineIndependent ℝ v) (width_pos : 0 < width)
    (hz : ContinuousOn z (Icc 0 width)) (rays_mem : ∀ s ∈ Icc 0 width, z s ∈ rays v L)
    (law : ∀ s ∈ Ioo 0 width, FollowsImageLaw v (z s))
    (good : ∀ s₀ ∈ Icc 0 width, ∃ E : Set ℝ, E.Countable ∧
      ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v → t₀ ∉ E →
        ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
          (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s₀ t = z s₀ t₀ + (t - t₀) • d) ∧
          ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
            z s t = z s₀ t + (s - s₀) • n) :
    ∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v →
      ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
        ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
          z s t = z s₀ t₀ + (t - t₀) • d + (s - s₀) • n := by
  intro s₀ hs₀ t₀ int
  -- a whole neighbourhood of the point lies in the interior
  have cont : ContinuousOn (fun w : ℝ × ℝ => z w.1 w.2) (Icc 0 width ×ˢ univ) :=
    continuous_eval.comp_continuousOn
      ((hz.comp continuousOn_fst fun w hw => hw.1).prodMk continuousOn_snd)
  obtain ⟨ρ, hρ, inside⟩ : ∃ ρ > 0, ∀ s ∈ Icc 0 width, |s - s₀| < ρ → ∀ t, |t - t₀| < ρ →
      z s t ∈ tetrahedronInterior v := by
    have h1 := (cont (s₀, t₀) ⟨hs₀, mem_univ _⟩)
      ((tetrahedronInterior v).isOpen.mem_nhds int)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h1
    refine ⟨ρ, hρ, fun s hs hss t htt => ?_⟩
    have mem : (s, t) ∈ ball (s₀, t₀) ρ ∩ Icc 0 width ×ˢ (univ : Set ℝ) := by
      refine ⟨?_, hs, mem_univ _⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hss, htt⟩
    exact hsub mem
  set τ := ρ / 2 with hτdef
  have hτ : 0 < τ := half_pos hρ
  have window (s : ℝ) (hs : s ∈ Icc 0 width) (hss : |s - s₀| < ρ) :
      ∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s t ∈ tetrahedronInterior v := fun t ht => by
    refine inside s hs hss t ?_
    have : |t - t₀| ≤ τ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  -- a good time near the given one
  obtain ⟨E, hE, straight⟩ := good s₀ hs₀
  obtain ⟨t₁, ht₁, off⟩ : ∃ t₁ ∈ Ioo (t₀ - τ) (t₀ + τ), t₁ ∉ E := by
    obtain ⟨u, hu, hE'⟩ := (hE.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.mpr (show t₀ - τ < t₀ + τ by linarith))
    exact ⟨u, hu, hE'⟩
  have int₁ : z s₀ t₁ ∈ tetrahedronInterior v :=
    window s₀ hs₀ (by rwa [sub_self, abs_zero]) t₁ (Ioo_subset_Icc_self ht₁)
  obtain ⟨n, d, τ₁, δ₁, hn, hd, hnd, hτ₁, hδ₁, line, move⟩ := straight t₁ int₁ off
  set a := min τ₁ (min (t₁ - (t₀ - τ)) (t₀ + τ - t₁)) with ha
  have a0 : 0 < a :=
    lt_min hτ₁ (lt_min (by linarith [ht₁.1]) (by linarith [ht₁.2]))
  have a1 : a ≤ τ₁ := min_le_left _ _
  have a2 : a ≤ t₁ - (t₀ - τ) := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : a ≤ t₀ + τ - t₁ := (min_le_right _ _).trans (min_le_right _ _)
  have t1w : t₁ ∈ Icc (t₀ - τ) (t₀ + τ) := Ioo_subset_Icc_self ht₁
  have t2w : t₁ + a ∈ Icc (t₀ - τ) (t₀ + τ) := ⟨by linarith [t1w.1], by linarith⟩
  have t2v : t₁ + a ∈ Icc (t₁ - τ₁) (t₁ + τ₁) := ⟨by linarith, by linarith⟩
  have t1v : t₁ ∈ Icc (t₁ - τ₁) (t₁ + τ₁) := ⟨by linarith, by linarith⟩
  set δ := min δ₁ (ρ / 2) with hδ
  have δ0 : 0 < δ := lt_min hδ₁ (half_pos hρ)
  have close (s : ℝ) (hss : |s - s₀| ≤ δ) : |s - s₀| < ρ :=
    (hss.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  -- the interior members near `s₀` are lines with the direction `d`
  have member (s : ℝ) (hs : s ∈ Ioo 0 width) (hss : |s - s₀| ≤ δ) :
      ∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s t = z s t₁ + (t - t₁) • d := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨p, hp⟩ := line_of_inside hv (rays_mem s hs') (law s hs) t1w
      (window s hs' (close s hss))
    have e : p = d := by
      have h1 := hp (t₁ + a) t2w
      have h2 := move s hs' (hss.trans (min_le_left _ _)) (t₁ + a) t2v
      have h3 := move s hs' (hss.trans (min_le_left _ _)) t₁ t1v
      rw [h2, h3, line _ t2v, add_sub_cancel_left] at h1
      have h4 : a • d = a • p := by
        refine add_left_cancel (a := z s₀ t₁ + (s - s₀) • n) ?_
        rw [← h1]
        abel
      exact (smul_right_injective Point a0.ne' h4).symm
    exact e ▸ hp
  -- differences of interior members
  have diff (s s' : ℝ) (hs : s ∈ Ioo 0 width) (hss : |s - s₀| ≤ δ) (hs' : s' ∈ Ioo 0 width)
      (hss' : |s' - s₀| ≤ δ) (t : ℝ) (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) :
      z s t = z s' t + (s - s') • n := by
    rw [member s hs hss t ht, member s' hs' hss' t ht,
      move s (Ioo_subset_Icc_self hs) (hss.trans (min_le_left _ _)) t₁ t1v,
      move s' (Ioo_subset_Icc_self hs') (hss'.trans (min_le_left _ _)) t₁ t1v]
    module
  -- an interior parameter near `s₀`
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ Ioo 0 width, |c - s₀| ≤ δ := by
    have mem : s₀ ∈ closure (Ioo 0 width) := by
      rwa [closure_Ioo width_pos.ne]
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.mp mem δ δ0
    rw [dist_comm, Real.dist_eq] at hd
    exact ⟨c, hc, hd.le⟩
  -- by continuity the same holds with the end members
  have all (s : ℝ) (hs : s ∈ Icc 0 width) (hss : |s - s₀| < δ) (t : ℝ)
      (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) : z s t = z c t + (s - c) • n := by
    set I := Ioo 0 width ∩ Ioo (s₀ - δ) (s₀ + δ) with hI
    have mem : s ∈ closure I := by
      have h1 : s ∈ closure (Ioo 0 width) := by
        rwa [closure_Ioo width_pos.ne]
      have h2 : Ioo (s₀ - δ) (s₀ + δ) ∈ 𝓝 s := by
        rw [abs_lt] at hss
        exact Ioo_mem_nhds (by linarith) (by linarith)
      rw [mem_closure_iff_nhds] at h1 ⊢
      intro U hU
      obtain ⟨u, hu, hu'⟩ := h1 _ (inter_mem hU h2)
      exact ⟨u, hu.1, hu', hu.2⟩
    have sub : I ⊆ Icc 0 width := inter_subset_left.trans Ioo_subset_Icc_self
    have eq : EqOn (fun s => z s t) (fun s => z c t + (s - c) • n) I := by
      intro u hu
      exact diff u c hu.1 (abs_le.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩) hc hcs t ht
    have left : ContinuousOn (fun s => z s t) (Icc 0 width) :=
      (continuous_eval_const t).comp_continuousOn hz
    have right : ContinuousOn (fun s => z c t + (s - c) • n) (Icc 0 width) :=
      (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).continuousOn
    have inI : closure I ⊆ Icc 0 width := closure_minimal sub isClosed_Icc
    exact eq.of_subset_closure (left.mono inI) (right.mono inI) subset_closure Subset.rfl mem
  refine ⟨n, d, τ, δ / 2, hn, hd, hnd, hτ, half_pos δ0, fun s hs hss t ht => ?_⟩
  have hss' : |s - s₀| < δ := hss.trans_lt (half_lt_self δ0)
  have s0' : |s₀ - s₀| < δ := by rwa [sub_self, abs_zero]
  have t0w : t₀ ∈ Icc (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  rw [all s hs hss' t ht, all s₀ hs₀ s0' t₀ t0w, member c hc hcs t ht,
    member c hc hcs t₀ t0w]
  module

end HearingTetrahedra.Wave.OrbitCover
