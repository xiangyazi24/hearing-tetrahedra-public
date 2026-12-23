import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon
import HearingTetrahedra.Wave.OrbitCover.OpticalEndNear
import HearingTetrahedra.Wave.OrbitCover.OpticalEndRow
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctRow
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorCover
import HearingTetrahedra.Wave.RowEvaluation.OpticalRowStatements

/-!
# The triangle at one end of an optical band

The end member of each direction of an optical band visits the corners of the least triangle of
its end row in order, is at the foot on the edge at the time of the straight window, and is the
limit of the members near the end, which in the window are its translates. The period of the
band is isolated and the rays of this period form a compact set.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L width : ℝ} {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ}
  {rows : Fin n → PhysicalRow v hv L hL} {K : Set Path} {carried : Finset (Fin n)}
  {x : ℝ → Path} {endRow : Bool → Fin n}

/-- The parameter of an end lies in the band. -/
theorem endParam_mem (hw : 0 ≤ width) (b : Bool) : endParam width b ∈ Icc 0 width := by
  cases b
  · exact ⟨le_rfl, hw⟩
  · exact ⟨hw, le_rfl⟩

/-- The members of the band are rays. -/
theorem OpticalBandData.member_mem (data : OpticalBandData rows K carried x width endRow) {s : ℝ}
    (hs : s ∈ Icc 0 width) : x s ∈ rays v L :=
  connectedComponentIn_subset _ _ (data.component s hs)

/-- The members of both directed families are rays. -/
theorem OpticalBandData.directed_mem (data : OpticalBandData rows K carried x width endRow)
    (d : Fin 2) {s : ℝ} (hs : s ∈ Icc 0 width) : directedFamily x d s ∈ rays v L := by
  rw [directedFamily]
  split_ifs
  · exact data.member_mem hs
  · exact periodicRay_reversePath (data.member_mem hs)

/-- **The triangle at one end of an optical band.** -/
theorem OpticalBandData.exists_endTriangle
    (data : OpticalBandData rows K carried x width endRow) (α : Fin 2 × Bool) :
    ∃ (k l : Face) (A B P Q P' Q' : Point) (κ : ℝ),
      (k = (rows (endRow α.2)).ρ 2 ∧ l = (rows (endRow α.2)).ρ 3 ∨
        k = (rows (endRow α.2)).ρ 3 ∧ l = (rows (endRow α.2)).ρ 2) ∧
      MirrorTriangle v ((rows (endRow α.2)).ρ 0) ((rows (endRow α.2)).ρ 1) k l A B P Q κ L ∧
      MirrorTriangle v ((rows (endRow α.2)).ρ 0) ((rows (endRow α.2)).ρ 1)
        ((rows (endRow α.2)).ρ 2) ((rows (endRow α.2)).ρ 3) A B P' Q' κ L ∧
      OpticalAngle v ((rows (endRow α.2)).ρ 0) ((rows (endRow α.2)).ρ 1) A B ∧
      directedFamily x α.1 (endParam width α.2) ∈ rays v L ∧
      OrderedVisits (directedFamily x α.1 (endParam width α.2)) L (A, P, Q) := by
  set R := rows (endRow α.2) with hR
  set y := directedFamily x α.1 (endParam width α.2) with hy
  have hend := endParam_mem data.band.width_pos.le α.2
  obtain ⟨p, q, κ, T, hopt⟩ := opticalTriangle_of_row R (data.optical α.2)
  have hy0 : x (endParam width α.2) ∈ rays v L := data.member_mem hend
  have visit := (mem_visitors_of_carries R T hy0 (data.carries α.2)).2
  have mem : y ∈ rays v L := data.directed_mem α.1 hend
  have corner (C : Point) (h : ∃ t, x (endParam width α.2) t = C) : ∃ t, y t = C := by
    obtain ⟨t, ht⟩ := h
    rw [hy, directedFamily]
    split_ifs
    · exact ⟨t, ht⟩
    · refine ⟨-t, ?_⟩
      change x (endParam width α.2) (- -t) = C
      rw [neg_neg, ht]
  obtain ⟨h1, h2, h3⟩ := visit
  rcases ordered_or_flipped (PeriodicRay.periodic mem) hL (corner _ h1) (corner _ h2)
    (corner _ h3) with hvis | hvis
  · exact ⟨_, _, _, _, p, q, p, q, κ, Or.inl ⟨rfl, rfl⟩, T, T, hopt, mem, hvis⟩
  · exact ⟨_, _, _, _, q, p, p, q, κ, Or.inr ⟨rfl, rfl⟩, T.swapMirror, T, hopt, mem, hvis⟩

/-- **The members near one end of an optical band.** The end member is at the foot at the time of
the window, the members near the end converge to it, and in every window before that time they are
its translates. -/
theorem OpticalBandData.endMember_limit
    (data : OpticalBandData rows K carried x width endRow) (α : Fin 2 × Bool) {nv : Point}
    {tA ξ₀ : ℝ} (window : IncomingWindow v x width α.2 α.1 nv tA ξ₀) {k l : Face}
    {A B P Q : Point} {κ : ℝ}
    (T : MirrorTriangle v ((rows (endRow α.2)).ρ 0) ((rows (endRow α.2)).ρ 1) k l A B P Q κ L)
    (mem : directedFamily x α.1 (endParam width α.2) ∈ rays v L)
    (hvis : OrderedVisits (directedFamily x α.1 (endParam width α.2)) L (A, P, Q)) :
    let y := directedFamily x α.1 (endParam width α.2)
    let z := fun s => directedFamily x α.1 (if α.2 then width - s else s)
    y tA = A ∧ Tendsto z (𝓝[>] 0) (𝓝 y) ∧ (∀ᶠ s in 𝓝[>] 0, z s ∈ rays v L) ∧
      ∀ ξ ∈ Ioc 0 ξ₀, ∀ᶠ s in 𝓝[>] 0, z s (tA - ξ) = y (tA - ξ) + s • nv := by
  intro y z
  have hw := data.band.width_pos
  -- the parameter at the distance `s` from the end
  set p : ℝ → ℝ := fun s => if α.2 then width - s else s with hp
  have p0 : p 0 = endParam width α.2 := by
    simp only [hp, endParam, sub_zero]
  have inside : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      p s ∈ Icc 0 width ∧ |p s - endParam width α.2| = s := by
    filter_upwards [Ioo_mem_nhdsGT hw] with s hs
    have abs_s : |s| = s := abs_of_pos hs.1
    cases hb : α.2
    · simp only [hp, hb, endParam, Bool.false_eq_true, if_false, sub_zero]
      exact ⟨⟨hs.1.le, hs.2.le⟩, abs_s⟩
    · simp only [hp, hb, endParam, if_true]
      refine ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_s]
  have foot : y tA = A := by
    obtain ⟨i, j, ij, hi, hj⟩ := window.edge
    exact T.eq_foot mem hvis ij hi hj
  have cont : ContinuousOn (directedFamily x α.1) (Icc 0 width) := by
    have rev : Continuous fun w : Path => reversePath w :=
      ContinuousMap.continuous_precomp (⟨fun u : ℝ => -u, continuous_neg⟩ : C(ℝ, ℝ))
    unfold directedFamily
    split_ifs
    · exact data.continuous
    · exact rev.comp_continuousOn data.continuous
  have lim : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have pc : Continuous p := by
      simp only [hp]
      split_ifs
      · exact continuous_const.sub continuous_id
      · exact continuous_id
    have h1 : Tendsto p (𝓝[>] 0) (𝓝[Icc 0 width] (endParam width α.2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, inside.mono fun s hs => hs.1⟩
      rw [← p0]
      exact pc.continuousAt.mono_left nhdsWithin_le_nhds
    exact (cont _ (endParam_mem hw.le α.2)).tendsto.comp h1
  refine ⟨foot, lim, inside.mono fun s hs => data.directed_mem α.1 hs.1, fun ξ hξ => ?_⟩
  obtain ⟨τ, δ, hτ, hδ, move⟩ := window.window ξ hξ
  filter_upwards [inside, Ioo_mem_nhdsGT hδ] with s hs hsδ
  have h1 := (move (p s) hs.1 (hs.2.le.trans hsδ.2.le) (tA - ξ) ⟨le_rfl, by linarith⟩).1
  rw [hs.2] at h1
  exact h1

/-- **The period of an optical band is isolated and its rays form a compact set.** -/
theorem isolatedPeriod_and_isCompact_rays (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (clock : firstActive v = (L : WithTop ℝ)) :
    (∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε) ∧ IsCompact (rays v L) := by
  refine ⟨periodIsolation v hv hs L hL clock.ge, ?_⟩
  obtain ⟨finite, -, compact⟩ := finiteCarriers v hv hs L hL clock.ge
  have union : rays v L = ⋃ C ∈ carriers v L, C := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun C hC => carrier_subset hC)
    obtain ⟨C, hC, hyC⟩ := exists_carrier hy
    exact mem_biUnion hC hyC
  rw [union]
  exact finite.isCompact_biUnion compact

end HearingTetrahedra.Wave.RowEvaluation
