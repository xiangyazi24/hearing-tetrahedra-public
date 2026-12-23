import HearingTetrahedra.Wave.ImageEvaluation.ImageBandReach

/-!
# The visited plane of a silent carrier

If the composite of the contact motions of an image ray of a silent carrier fixes a vector `e`
besides the direction, every point of the tetrahedron on the plane through the base point spanned
by the direction and `e` is the base point of a ray of the carrier. The displaced rays belong to
the carrier and depend continuously on the displacement.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {K : Set Path} {y : Path} {n : ℕ} {T : ℕ → ℝ}
  {d : ℕ → Point} {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

/-- The base points of the rays of the carrier. -/
def starts (K : Set Path) : Set Point := (fun z : Path => z 0) '' K

theorem isClosed_starts (hK : IsCompact K) : IsClosed (starts K) :=
  (hK.image (continuous_eval_const 0)).isClosed

private theorem combination_interior {p x : Point} (hp : ∀ k, 0 < bary v k p)
    (hx : ∀ k, 0 ≤ bary v k x) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (k : Fin 4) :
    0 < bary v k ((1 - r) • x + r • p) := by
  rw [OrbitCover.bary_combination k x p (by ring)]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) (hx k)) (mul_pos hr.1 (hp k))

/-- **The visited plane.** If the composite motion of an image ray of a silent carrier fixes `e`,
every point of the tetrahedron on the plane through the base point spanned by the direction and
`e` is the base point of a ray of the carrier. -/
theorem mem_starts_of_plane (closed : ImageLawClosed) (h : SilentCarrier v L K) (hK : IsCompact K) (hy : y ∈ K)
    (hlaw : FollowsImageLaw v y) (hU : Unfolding v y L n T d M c) {e : Point}
    (he : (holonomy M n).linearIsometryEquiv e = e) {x : Point} (hx : ∀ k, 0 ≤ bary v k x)
    {α β : ℝ} (hxy : x - y 0 = α • d 0 + β • e) : x ∈ starts K := by
  have hd : (holonomy M n).linearIsometryEquiv (d 0) = d 0 := by
    have h1 := hU.holonomy_dir n
    have h2 := hU.dir_period 0
    rw [zero_add] at h2
    rwa [h2] at h1
  have hin : ∀ k, 0 < bary v k (y 0) := by
    have := hU.inside 0
    rwa [hU.zero] at this
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot one_pos
  have hf : Continuous fun r : ℝ => (1 - r) • x + r • y 0 := by fun_prop
  have h0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • y 0 = x := by simp
  rw [← (isClosed_starts hK).closure_eq, ← h0]
  refine mem_closure_of_tendsto (b := 𝓝[Ioc (0 : ℝ) 1] 0)
    (hf.continuousWithinAt (s := Ioc 0 1) (x := 0))
    (eventually_nhdsWithin_of_forall fun r hr => ?_)
  set w := (1 - r) • x + r • y 0 - y 0 with hw
  have hw' : y 0 + w = (1 - r) • x + r • y 0 := by rw [hw]; abel
  have hfix : (holonomy M n).linearIsometryEquiv w = w := by
    have h1 : w = (1 - r) • (α • d 0 + β • e) := by
      rw [← hxy, hw]
      module
    rw [h1, map_smul, map_add, map_smul, map_smul, hd, he]
  obtain ⟨z, hz, -, hz0, -⟩ := exists_ray_along closed h hK hy hlaw hU hfix
    (by rw [hw']; exact combination_interior hin hx hr)
  exact ⟨z, hz, hz0.trans hw'⟩

/-- A family of rays that depends on the vector without increasing distances converges. -/
theorem tendsto_family {Y : Point → Path} {ρ : ℝ}
    (hY : ∀ w w' : Point, ‖w‖ < ρ → (holonomy M n).linearIsometryEquiv w = w → ‖w'‖ < ρ →
      (holonomy M n).linearIsometryEquiv w' = w' → ∀ s, dist (Y w s) (Y w' s) ≤ dist w w')
    {e : Point} (he : (holonomy M n).linearIsometryEquiv e = e) {β : ℝ} (hβ : ‖β • e‖ < ρ)
    (a : ℝ) :
    Tendsto (fun ε : ℝ => timeShift (Y ((β + ε) • e)) a) (𝓝 0)
      (𝓝 (timeShift (Y (β • e)) a)) := by
  have hfix (r : ℝ) : (holonomy M n).linearIsometryEquiv (r • e) = r • e := by rw [map_smul, he]
  have hc : Continuous fun ε : ℝ => (β + ε) • e := by fun_prop
  have hadm : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖(β + ε) • e‖ < ρ :=
    hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hβ))
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun C _ => ?_
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), dist (β • e) ((β + ε) • e) < η := by
    have hd : Continuous fun ε : ℝ => dist (β • e) ((β + ε) • e) := continuous_const.dist hc
    exact hd.continuousAt.eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [hadm, h1] with ε h2 h3 s _
  rw [timeShift_apply, timeShift_apply]
  exact (hY _ _ hβ (hfix _) h2 (hfix _) _).trans_lt h3

/-- The displaced rays of a ray of the carrier lie in the carrier. -/
theorem displaced_mem (h : SilentCarrier v L K) (hy : y ∈ K) {Y : Point → Path} {ρ : ℝ}
    (hray : ∀ w : Point, ‖w‖ < ρ → (holonomy M n).linearIsometryEquiv w = w → Y w ∈ rays v L)
    (hY : ∀ w w' : Point, ‖w‖ < ρ → (holonomy M n).linearIsometryEquiv w = w → ‖w'‖ < ρ →
      (holonomy M n).linearIsometryEquiv w' = w' → ∀ s, dist (Y w s) (Y w' s) ≤ dist w w')
    (h0 : Y 0 = y) {e : Point} (he : (holonomy M n).linearIsometryEquiv e = e)
    (hρ : ‖e‖ < ρ) : Y e ∈ K := by
  have hadm : ∀ r ∈ Icc (0 : ℝ) 1, ‖r • e‖ < ρ := fun r hr => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hρ
  have hcont : ContinuousOn (fun r : ℝ => Y (r • e)) (Icc 0 1) := by
    intro r hr
    have h1 := tendsto_family hY he (hadm r hr) 0
    have h2 (z : Path) : timeShift z 0 = z :=
      ContinuousMap.ext fun u => by rw [timeShift_apply, add_zero]
    simp only [h2] at h1
    have h3 : Tendsto (fun x : ℝ => x - r) (𝓝 r) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (x := r) (f := fun x : ℝ => x - r)
    have h4 := h1.comp h3
    simp only [Function.comp_def, add_sub_cancel] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hpre : IsPreconnected ((fun r : ℝ => Y (r • e)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ hcont
  have hrays : (fun r : ℝ => Y (r • e)) '' Icc 0 1 ⊆ rays v L := by
    rintro _ ⟨r, hr, rfl⟩
    exact hray _ (hadm r hr) (by rw [map_smul, he])
  have hy' : y ∈ (fun r : ℝ => Y (r • e)) '' Icc 0 1 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by
      change Y ((0 : ℝ) • e) = y
      rw [zero_smul, h0]⟩
  obtain ⟨y₀, -, hK⟩ := h.carrier
  have h1 := hpre.subset_connectedComponentIn hy' hrays
  have h2 : Y e ∈ (fun r : ℝ => Y (r • e)) '' Icc 0 1 :=
    ⟨1, right_mem_Icc.mpr zero_le_one, by
      change Y ((1 : ℝ) • e) = Y e
      rw [one_smul]⟩
  rw [← hK] at hy ⊢
  rcases hy with hy | hy
  · exact Or.inl (connectedComponentIn_eq hy ▸ h1 h2)
  · exact Or.inr (connectedComponentIn_eq hy ▸ h1 h2)

end HearingTetrahedra.Wave.ImageEvaluation
