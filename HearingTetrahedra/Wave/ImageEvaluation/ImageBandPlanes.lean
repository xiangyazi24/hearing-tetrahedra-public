import HearingTetrahedra.Wave.ImageEvaluation.ImageBandFamily

/-!
# Flight planes beyond a contact

The visited plane of a flight passes through a contact: its images under the motions of the
contact group, near interior points, are visited planes as well.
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

/-- The point of the plane of a contact with the coordinates `p` along the direction and the
displacement. -/
def planePoint (x d e : Point) (p : ℝ × ℝ) : Point := x + (p.1 • d + p.2 • e)

/-- **Flight planes beyond a contact.** If a motion `N` of the contact group takes a point of the
plane of the contact into the open cone, then the image plane through nearby interior points is a
visited plane. -/
theorem mem_starts_of_chamber (closed : ImageLawClosed) (h : SilentCarrier v L K) (hK : IsCompact K) (hy : y ∈ K)
    (hU : Unfolding v y L n T d M c) {j : ℕ} {s : ℝ} (hs : s ∈ Ioo (T j) (T (j + 1)))
    (hc : c j = y s) (hline : y s = y (T j) + (s - T j) • d j) {e : Point}
    (he : (holonomy M n).linearIsometryEquiv e = e)
    {N : Point ≃ᵃⁱ[ℝ] Point} (hN : N ∈ contactGroup v (contactFaces v (c j))) {p : ℝ × ℝ}
    (hp : N (planePoint (c j) (d j) (Unfolding.shiftAt M e j) p) ∈ openCone v (c j)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : Point, (∀ k, 0 ≤ bary v k x) → ∀ α β : ℝ,
      x - N (planePoint (c j) (d j) (Unfolding.shiftAt M e j) (t • p)) =
          α • N.linearIsometryEquiv (d j) +
            β • N.linearIsometryEquiv (Unfolding.shiftAt M e j) → x ∈ starts K := by
  have hv := h.independent
  set ej := Unfolding.shiftAt M e j with hej
  obtain ⟨I, U, E, hch⟩ := hU.chart j
  have hcen := hU.center j
  obtain ⟨ρ, hρ, Y, hY, hYd⟩ := hU.exists_displaced hv y.continuous
  have h0 : Y 0 = y := by
    have h1 := (hY 0 (by rwa [norm_zero]) (map_zero _)).2.2.2.2
    refine ContinuousMap.ext fun u => ?_
    have h2 := h1 u
    rwa [norm_zero, dist_le_zero] at h2
  -- the image of a point of the plane
  have himage (a : ℝ × ℝ) : N (planePoint (c j) (d j) ej a) =
      c j + N.linearIsometryEquiv (a.1 • d j + a.2 • ej) := motion_about hch hN _
  have hscale (t : ℝ) (ht : 0 < t) :
      N (planePoint (c j) (d j) ej (t • p)) ∈ openCone v (c j) := by
    intro k hk
    have h1 : bary v k (N (planePoint (c j) (d j) ej (t • p))) =
        t * bary v k (N (planePoint (c j) (d j) ej p)) := by
      have h2 : bary v k (c j) = 0 := by simpa [contactFaces] using hk
      rw [himage, himage, bary_add, bary_add, h2, zero_add, zero_add,
        show (t • p).1 • d j + (t • p).2 • ej = t • (p.1 • d j + p.2 • ej) by
          rw [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_smul, smul_eq_mul,
            smul_eq_mul],
        map_smul, real_inner_smul_right]
    rw [h1]
    exact mul_pos ht (hp k hk)
  -- choose the scale
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ),
      N (planePoint (c j) (d j) ej (t • p)) ∈ offFaces v (contactFaces v (c j)) ∧
        ‖(t * p.2) • e‖ < ρ ∧ s + t * p.1 ∈ Ioo (T j) (T (j + 1)) := by
    have hcont : Continuous fun t : ℝ => N (planePoint (c j) (d j) ej (t • p)) := by
      unfold planePoint
      exact N.continuous.comp (by fun_prop)
    have hbase : N (planePoint (c j) (d j) ej ((0 : ℝ) • p)) ∈
        offFaces v (contactFaces v (c j)) := by
      rw [zero_smul, himage, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, add_zero,
        map_zero, add_zero]
      intro k hk
      exact (hcen k).lt_of_ne' fun h1 => hk (by simpa [contactFaces] using h1)
    refine Filter.Eventually.and
      (hcont.continuousAt.eventually ((isOpen_offFaces _).mem_nhds hbase))
      (Filter.Eventually.and ?_ ?_)
    · have h1 : Continuous fun t : ℝ => ‖(t * p.2) • e‖ := by fun_prop
      exact h1.continuousAt.eventually (gt_mem_nhds (by simpa using hρ))
    · have h1 : Continuous fun t : ℝ => s + t * p.1 := by fun_prop
      exact h1.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hs))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  set t := r / 2 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨hoff, hnorm, htime⟩ := hball (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0, ht]
    linarith)
  refine ⟨t, ht0, fun x hx α β hxy => ?_⟩
  set a := t * p.1 with ha
  set b := t * p.2 with hb
  set q := N (planePoint (c j) (d j) ej (a, b)) with hq
  have hqin : ∀ k, 0 < bary v k q := fun k => by
    by_cases hk : k ∈ contactFaces v (c j)
    · rw [hq, show ((a, b) : ℝ × ℝ) = t • p by rw [ha, hb]; rfl]
      exact hscale t ht0 k hk
    · rw [hq, show ((a, b) : ℝ × ℝ) = t • p by rw [ha, hb]; rfl]
      exact hoff k hk
  have hbe (r : ℝ) : (holonomy M n).linearIsometryEquiv (r • e) = r • e := by rw [map_smul, he]
  have hshift (r : ℝ) : Unfolding.shiftAt M (r • e) j = r • ej := by
    rw [hej, Unfolding.shiftAt, Unfolding.shiftAt, map_smul]
  -- the displaced rays pass the images of the points of the plane
  have hvalue (r : ℝ) (hr : ‖r • e‖ < ρ) (u : ℝ) (hu : s + u ∈ Icc (T j) (T (j + 1))) :
      Y (r • e) (s + u) = fold v (c j) (planePoint (c j) (d j) ej (u, r)) := by
    have h1 := ((hY _ hr (hbe r)).2.2.1.piece j _ hu).1
    have h2 := (hY _ hr (hbe r)).2.2.1
    have h3 : Y (r • e) (T j) = y (T j) + r • ej := by
      have h4 := h2.holonomy_start j
      have h5 := hU.holonomy_start j
      rw [(hY _ hr (hbe r)).2.2.2.1] at h4
      apply (holonomy M j).injective
      rw [h4, motion_add, h5, ← hshift r, Unfolding.shiftAt,
        LinearIsometryEquiv.apply_symm_apply]
      abel
    rw [h1, h3, planePoint, hc, hline]
    congr 1
    module
  set z := timeShift (Y (b • e)) (s + a) with hz
  have hYK : Y (b • e) ∈ K := displaced_mem h hy (fun w hw hfix => (hY w hw hfix).1) hYd h0
    (hbe b) hnorm
  have hzK : z ∈ K := h.shift_mem hYK _
  have hzlaw : FollowsImageLaw v z := (hY _ hnorm (hbe b)).2.1.timeShift _
  have hz0 : z 0 = q := by
    rw [hz, timeShift_apply, zero_add, hvalue b hnorm a ⟨htime.1.le, htime.2.le⟩]
    exact fold_eq hv hch hcen hN fun k _ => (hqin k).le
  have hzin : ∀ k, 0 < bary v k (z 0) := hz0 ▸ hqin
  obtain ⟨m, T₁, d₁, M₁, c₁, hU₁, hnear⟩ := exists_unfolding_near h hzK hzlaw hzin
  -- the composite of the new ray fixes the image of the displacement
  have hopen : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ k, 0 < bary v k (N (planePoint (c j) (d j) ej (a, b + ε))))
      ∧ ‖(b + ε) • e‖ < ρ := by
    have hcont : Continuous fun ε : ℝ => N (planePoint (c j) (d j) ej (a, b + ε)) := by
      unfold planePoint
      exact N.continuous.comp (by fun_prop)
    refine Filter.Eventually.and (eventually_all.mpr fun k => ?_) ?_
    · have h1 : Continuous fun ε : ℝ => bary v k (N (planePoint (c j) (d j) ej (a, b + ε))) := by
        have h2 : Continuous (bary v k) := by
          unfold bary
          fun_prop
        exact h2.comp hcont
      refine h1.continuousAt.eventually (lt_mem_nhds ?_)
      change 0 < bary v k (N (planePoint (c j) (d j) ej (a, b + 0)))
      rw [add_zero]
      exact hqin k
    · have h1 : Continuous fun ε : ℝ => ‖(b + ε) • e‖ := by fun_prop
      exact h1.continuousAt.eventually (gt_mem_nhds (by simpa using hnorm))
  have hNe : (holonomy M₁ m).linearIsometryEquiv (N.linearIsometryEquiv ej) =
      N.linearIsometryEquiv ej := by
    set W : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0 : ℝ)) with hW
    have hWle : (W : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
    have hW0 : (W : Filter ℝ) ≤ 𝓝 0 := hWle.trans nhdsWithin_le_nhds
    have hZ : Tendsto (fun ε : ℝ => timeShift (Y ((b + ε) • e)) (s + a)) W (𝓝 z) :=
      (tendsto_family hYd he hnorm (s + a)).mono_left hW0
    have hmem : ∀ᶠ ε in (W : Filter ℝ), timeShift (Y ((b + ε) • e)) (s + a) ∈ K ∧
        FollowsImageLaw v (timeShift (Y ((b + ε) • e)) (s + a)) := by
      refine (hopen.filter_mono hW0).mono fun ε hε => ?_
      exact ⟨h.shift_mem (displaced_mem h hy (fun w hw hfix => (hY w hw hfix).1) hYd h0
        (hbe _) hε.2) _, (hY _ hε.2 (hbe _)).2.1.timeShift _⟩
    have hfix := hnear W _ hZ hmem
    have hne : ∀ᶠ ε in (W : Filter ℝ), ε ≠ 0 := hWle self_mem_nhdsWithin
    have hopen' : ∀ᶠ ε in (W : Filter ℝ), (∀ k, 0 < bary v k
        (N (planePoint (c j) (d j) ej (a, b + ε)))) ∧ ‖(b + ε) • e‖ < ρ :=
      hopen.filter_mono hW0
    obtain ⟨ε, h1, h2, h3⟩ := (hfix.and (hne.and hopen')).exists
    have h4 : timeShift (Y ((b + ε) • e)) (s + a) 0 - z 0 = ε • N.linearIsometryEquiv ej := by
      rw [timeShift_apply, zero_add, hvalue _ h3.2 a ⟨htime.1.le, htime.2.le⟩,
        fold_eq hv hch hcen hN fun k _ => (h3.1 k).le, hz0, hq, himage, himage]
      rw [add_sub_add_left_eq_sub, ← map_sub, ← map_smul]
      congr 1
      module
    rw [h4, map_smul] at h1
    exact smul_right_injective Point h2 h1
  have hdir : d₁ 0 = N.linearIsometryEquiv (d j) := by
    obtain ⟨δ, hδ, hstr⟩ := hU₁.start_straight hv
    have hgood : ∀ᶠ u in 𝓝 (0 : ℝ),
        (∀ k, 0 < bary v k (N (planePoint (c j) (d j) ej (a + u, b)))) ∧
          s + (a + u) ∈ Ioo (T j) (T (j + 1)) := by
      have hcont : Continuous fun u : ℝ => N (planePoint (c j) (d j) ej (a + u, b)) := by
        unfold planePoint
        exact N.continuous.comp (by fun_prop)
      refine Filter.Eventually.and (eventually_all.mpr fun k => ?_) ?_
      · have h1 : Continuous fun u : ℝ => bary v k (N (planePoint (c j) (d j) ej (a + u, b))) := by
          have h2 : Continuous (bary v k) := by
            unfold bary
            fun_prop
          exact h2.comp hcont
        refine h1.continuousAt.eventually (lt_mem_nhds ?_)
        change 0 < bary v k (N (planePoint (c j) (d j) ej (a + 0, b)))
        rw [add_zero]
        exact hqin k
      · have h1 : Continuous fun u : ℝ => s + (a + u) := by fun_prop
        exact h1.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
          change s + (a + 0) ∈ Ioo (T j) (T (j + 1))
          rwa [add_zero]))
    obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.mp hgood
    set u := min δ (r' / 2) with hu
    have hu0 : 0 < u := lt_min hδ (by positivity)
    obtain ⟨h1, h2⟩ := hball' (y := u) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
      exact (min_le_right _ _).trans_lt (by linarith))
    have h3 := hstr u ⟨hu0.le, min_le_left _ _⟩
    have h4 : z u = q + u • N.linearIsometryEquiv (d j) := by
      rw [hz, timeShift_apply, show u + (s + a) = s + (a + u) by ring,
        hvalue b hnorm (a + u) ⟨h2.1.le, h2.2.le⟩,
        fold_eq hv hch hcen hN fun k _ => (h1 k).le, hq, himage, himage, add_assoc, ← map_smul,
        ← map_add]
      congr 2
      module
    rw [h4, hz0] at h3
    exact smul_right_injective Point hu0.ne' (add_left_cancel h3).symm
  refine mem_starts_of_plane closed h hK hzK hzlaw hU₁ hNe hx (α := α) (β := β) ?_
  rw [hz0, hdir]
  exact hxy

end HearingTetrahedra.Wave.ImageEvaluation
