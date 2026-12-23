import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPolygon
import HearingTetrahedra.Wave.ImageEvaluation.ImageBandEnds
import HearingTetrahedra.Wave.ImageEvaluation.ImageBandSides

/-!
# Silent carriers contain no bands

The linear part of the composite of the contact motions along an image orbit of a silent carrier
fixes only the multiples of the direction of the orbit. If it fixed more, every interior point
of space, or of a plane, would be the base point of an image ray of the carrier. In the plane
case no flight plane meets an active edge, the side of this edge is kept at every contact, and
the composite would have to preserve the normal of the plane while it reverses it.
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

/-- **The composite fixes only the direction.** For an image ray of a silent carrier made of
folded pieces with straight contacts, the vectors fixed by the linear part of the composite of
the motions are multiples of the initial direction. -/
private theorem exists_smul_of_fixed (closed : ImageLawClosed) (h : SilentCarrier v L K)
    (hK : IsCompact K) (hy : y ∈ K)
    (hlaw : FollowsImageLaw v y) (hU : Unfolding v y L n T d M c)
    (hcontact : ∀ j < n, ∃ s ∈ Ioo (T j) (T (j + 1)),
      c j = y s ∧ y s = y (T j) + (s - T j) • d j)
    {w : Point} (hw : (holonomy M n).linearIsometryEquiv w = w) : ∃ r : ℝ, w = r • d 0 := by
  have hv := h.independent
  set A := (holonomy M n).linearIsometryEquiv with hA
  by_contra hcon
  have hd1 : ‖d 0‖ = 1 := hU.norm 0
  have hdne : d 0 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hd1
    exact zero_ne_one hd1
  have hdA : A (d 0) = d 0 := by
    have h1 := hU.holonomy_dir n
    have h2 := hU.dir_period 0
    rw [zero_add] at h2
    rwa [h2] at h1
  set e := w - ⟪d 0, w⟫ • d 0 with he
  have he0 : e ≠ 0 := fun h0 => hcon ⟨_, sub_eq_zero.mp h0⟩
  have heA : A e = e := by rw [he, map_sub, map_smul, hdA, hw]
  have hde : ⟪d 0, e⟫ = 0 := by
    rw [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd1]
    ring
  -- a normal of the fixed plane
  obtain ⟨n₀, hn0, hdn, hen⟩ : ∃ n₀ : Point, n₀ ≠ 0 ∧ ⟪d 0, n₀⟫ = 0 ∧ ⟪e, n₀⟫ = 0 := by
    have hpair : LinearIndependent ℝ ![d 0, e] := by
      refine LinearIndependent.pair_iff.mpr fun s t hst => ⟨?_, ?_⟩
      · have h1 := congrArg (fun z => ⟪d 0, z⟫) hst
        simp only [inner_add_right, real_inner_smul_right, hde, mul_zero, add_zero,
          inner_zero_right, real_inner_self_eq_norm_sq, hd1, one_pow, mul_one] at h1
        exact h1
      · have h1 := congrArg (fun z => ⟪e, z⟫) hst
        simp only [inner_add_right, real_inner_smul_right, real_inner_comm (d 0) e, hde,
          mul_zero, zero_add, inner_zero_right, real_inner_self_eq_norm_sq] at h1
        exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr he0))
    have h1 := finrank_orthogonal_pair hpair
    obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (h1 ▸ one_pos)
    have h2 := (Submodule.mem_orthogonal _ _).mp z.2
    exact ⟨z, fun h0 => hz (Subtype.ext h0),
      h2 _ (Submodule.subset_span ⟨0, rfl⟩), h2 _ (Submodule.subset_span ⟨1, rfl⟩)⟩
  have hin : ∀ k, 0 < bary v k (y 0) := by
    have := hU.inside 0
    rwa [hU.zero] at this
  have hfill_false : ¬ (∀ x : Point, (∀ k, 0 < bary v k x) → x ∈ starts K) := fun hfill =>
    not_interior_subset_starts hv h.shape h.pos h.le h.carrier hK h.silent fun x hx =>
      hfill x ((ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv x).mp hx)
  have hcoords := exists_coords hdne he0 hn0 hde hdn hen
  have hAn : A n₀ = -n₀ := by
    have h1 : ⟪d 0, A n₀⟫ = 0 := by
      conv_lhs => rw [← hdA]
      rw [A.inner_map_map, hdn]
    have h2 : ⟪e, A n₀⟫ = 0 := by
      conv_lhs => rw [← heA]
      rw [A.inner_map_map, hen]
    obtain ⟨α, β, γ, h3, -⟩ := hcoords (A n₀)
    have hα : α = 0 := by
      have h4 := congrArg (fun z => ⟪d 0, z⟫) h3
      simp only [inner_add_right, real_inner_smul_right, h1, hde, hdn, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hd1, one_pow, mul_one] at h4
      exact h4.symm
    have hβ : β = 0 := by
      have h4 := congrArg (fun z => ⟪e, z⟫) h3
      simp only [inner_add_right, real_inner_smul_right, h2, real_inner_comm (d 0) e, hde, hen,
        mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq] at h4
      exact (mul_eq_zero.mp h4.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr he0))
    rw [hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at h3
    have h4 : |γ| = 1 := by
      have h5 := congrArg norm h3
      rw [A.norm_map, norm_smul, Real.norm_eq_abs] at h5
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn0) (by rw [one_mul]; exact h5.symm)
    rcases (abs_eq zero_le_one).mp h4 with h5 | h5
    swap
    · rw [h3, h5, neg_one_smul]
    exfalso
    rw [h5, one_smul] at h3
    -- the composite is the identity on directions and space is filled
    refine hfill_false fun x hx => ?_
    have hfix : A (x - y 0) = x - y 0 := by
      obtain ⟨α, β, γ, h6, -⟩ := hcoords (x - y 0)
      rw [h6, map_add, map_add, map_smul, map_smul, map_smul, hdA, heA, h3]
    obtain ⟨z, hz, -, hz0, -⟩ := exists_ray_along closed h hK hy hlaw hU hfix
      (by rwa [add_sub_cancel])
    exact ⟨z, hz, hz0.trans (add_sub_cancel _ _)⟩
  -- an active edge
  have hfin : firstActive v ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (firstActive_le_two_mul_minAltitude hv h.shape)
  have hne : {t | FeasibleTriangle v t}.Nonempty := by
    by_contra h0
    exact hfin (by simp [firstActive, h0])
  obtain ⟨t, ht⟩ := hne
  obtain ⟨k, l, hedge, hk, hl⟩ : ActiveContact v t.1 := ht.2.2.2.1
  have htwo : ∀ k l : Fin 4, ∃ a b : Fin 4, a ≠ b ∧ a ≠ k ∧ a ≠ l ∧ b ≠ k ∧ b ≠ l := by
    decide
  obtain ⟨a, b, hab, hak, hal, hbk, hbl⟩ := htwo k l
  have hF : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • v a + r • v b ∉ starts K := by
    rintro r hr ⟨z, hz, hz0⟩
    change z 0 = _ at hz0
    have hzr : PeriodicRay v L z := carrier_subset h.carrier hz
    refine not_activeContact_of_not_carries hv h.pos h.le h.carrier h.silent hz
      (lipschitz_of_periodicRay hzr) (exists_mem_faces_of_periodicRay hv h.pos hzr) 0
      ⟨k, l, hedge, ?_, ?_⟩
    · rw [mem_faces, hz0, OrbitCover.bary_combination k (v a) (v b) (by ring), FourFacePaths.bary_vertex v hv,
        FourFacePaths.bary_vertex v hv, if_neg hak.symm, if_neg hbk.symm]
      ring
    · rw [mem_faces, hz0, OrbitCover.bary_combination l (v a) (v b) (by ring), FourFacePaths.bary_vertex v hv,
        FourFacePaths.bary_vertex v hv, if_neg hal.symm, if_neg hbl.symm]
      ring
  have hvert : ∀ i m : Fin 4, v i ∈ starts K → v m ∈ starts K → i = m := by
    rintro i m ⟨z, hz, hzi⟩ ⟨z', hz', hzm⟩
    exact vertex_eq_of_visits hv h.shape h.pos h.le (carrier_subset h.carrier hz)
      (carrier_subset h.carrier hz') ⟨0, hzi⟩ ⟨0, hzm⟩
  -- the flight planes through the contacts
  set σ : ℕ → ℝ := fun j => ⟪Unfolding.shiftAt M n₀ j, v a - c j⟫ with hσ
  have hnext : ∀ j < n, ⟪Unfolding.shiftAt M n₀ (j + 1), v a - c j⟫ = σ (j + 1) := by
    intro j hj
    have hperp : ⟪Unfolding.shiftAt M n₀ (j + 1), d (j + 1)⟫ = 0 := by
      have h1 : (holonomy M (j + 1)).linearIsometryEquiv (Unfolding.shiftAt M n₀ (j + 1)) = n₀ :=
        (holonomy M (j + 1)).linearIsometryEquiv.apply_symm_apply n₀
      rw [← (holonomy M (j + 1)).linearIsometryEquiv.inner_map_map, h1, hU.holonomy_dir,
        real_inner_comm, hdn]
    obtain ⟨s, hs, hc, hline⟩ := hcontact j hj
    have h1 : c j = y (T (j + 1)) - (T (j + 1) - s) • d (j + 1) := by
      obtain ⟨I, U, E, hch⟩ := hU.chart j
      apply (M j).injective
      rw [motion_fixes hch (hU.motion j)]
      have h2 : y (T (j + 1)) - (T (j + 1) - s) • d (j + 1) =
          y (T (j + 1)) + (-(T (j + 1) - s)) • d (j + 1) := by module
      rw [h2, motion_add, map_smul, hU.turn, hU.join, hc, hline]
      module
    obtain ⟨r, hr⟩ : ∃ r : ℝ, c (j + 1) - c j = r • d (j + 1) := by
      rcases (Nat.succ_le_of_lt hj).lt_or_eq with hlt | heq
      · obtain ⟨s', -, hc', hline'⟩ := hcontact (j + 1) hlt
        refine ⟨(s' - T (j + 1)) + (T (j + 1) - s), ?_⟩
        rw [hc', hline', h1]
        module
      · change j + 1 = n at heq
        obtain ⟨s', -, hc', hline'⟩ := hcontact 0 hU.count
        have h3 : c (j + 1) = c 0 := by
          rw [heq]
          simpa only [zero_add] using hU.center_period 0
        have h4 : d (j + 1) = d 0 := by
          rw [heq]
          simpa only [zero_add] using hU.dir_period 0
        have h5 : y (T (j + 1)) = y (T 0) := by
          have h6 := hU.time_period 0
          rw [zero_add] at h6
          rw [heq, h6, hU.periodic]
        refine ⟨(s' - T 0) + (T (j + 1) - s), ?_⟩
        rw [h3, hc', hline', h1, h4, h5]
        module
    change _ = ⟪Unfolding.shiftAt M n₀ (j + 1), v a - c (j + 1)⟫
    have h7 : v a - c (j + 1) = (v a - c j) - r • d (j + 1) := by
      rw [← hr]
      abel
    conv_rhs => rw [h7, inner_sub_right, real_inner_smul_right, hperp, mul_zero, sub_zero]
  have hstep : ∀ j < n, 0 < σ j * σ (j + 1) := by
    intro j hj
    obtain ⟨s, hs, hc, hline⟩ := hcontact j hj
    rw [← hnext j hj]
    exact side_kept closed h hK hy hU hs hc hline heA he0 hn0 hde hdn hen hab hF hvert
  have hchain : ∀ j ≤ n, 1 ≤ j → 0 < σ 0 * σ j := by
    intro j
    induction j with
    | zero => exact fun _ h0 => absurd h0 (by omega)
    | succ j ih =>
      intro hj _
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        exact hstep 0 (by omega)
      have h1 := ih (by omega) h0
      have h2 := hstep j (by omega)
      have h3 := mul_pos h1 h2
      have h4 : σ 0 * σ j * (σ j * σ (j + 1)) = σ 0 * σ (j + 1) * σ j ^ 2 := by ring
      exact pos_of_mul_pos_left (h4 ▸ h3) (sq_nonneg _)
  have hlast : σ n = -σ 0 := by
    have h1 : Unfolding.shiftAt M n₀ n = -n₀ := by
      apply A.injective
      rw [map_neg, hAn, neg_neg]
      exact A.apply_symm_apply n₀
    have h2 : c n = c 0 := by simpa only [zero_add] using hU.center_period 0
    change ⟪Unfolding.shiftAt M n₀ n, v a - c n⟫ = -⟪Unfolding.shiftAt M n₀ 0, v a - c 0⟫
    have h3 : Unfolding.shiftAt M n₀ 0 = n₀ := rfl
    rw [h1, h2, h3, inner_neg_left]
  have h1 := hchain n le_rfl hU.count
  rw [hlast, mul_neg] at h1
  exact absurd h1 (not_lt.mpr (neg_nonpos.mpr (mul_self_nonneg _)))

/-- **Silent carriers contain no bands.** Every orbit of a silent carrier with the image law is an
isolated axis of the product of mirrors that unfolds it. -/
theorem silentCarriersWithoutBands (closed : ImageLawClosed) :
    SilentCarriersWithoutBands := by
  intro v L K h O hO hlaw q a τ hP I hI x hx
  obtain ⟨-, -, hcomp⟩ := finiteCarriers v h.independent h.shape L h.pos h.le
  have hK : IsCompact K := hcomp K h.carrier
  obtain ⟨T, d, M, c, hU, hd, hM, hdir, hcontact⟩ := exists_unfolding_of_itinerary_contacts
    h.independent hP hlaw (fun t => h.hasChart hO t) I hI
  -- the gap of duration zero has the trivial motion
  have h0 : I.motion 0 = 1 := by
    have h1 : imageMotion (I.group 0) (I.place 0) 1 = 1 := by
      ext1 z
      change (I.place 0).symm ((I.group 0).action 1 (I.place 0 z)) = z
      rw [map_one]
      exact (I.place 0).symm_apply_apply z
    have h2 : (1 : (I.group 0).Element) = I.element 0 := by
      refine I.unique 0 1 ?_
      rw [h1]
      change dist (O.path 0) (O.path 0) = 0
      exact dist_self _
    change imageMotion (I.group 0) (I.place 0) (I.element 0) = 1
    rw [← h2, h1]
  have hx0 : x 0 = x 1 := by
    have h1 := hx 0
    rw [h0, zero_add] at h1
    exact h1.symm
  set w := x 1 with hw
  have hchain : ∀ k (hk : k ≤ q),
      (holonomy M k).linearIsometryEquiv (x (Fin.succ ⟨k, by omega⟩)) = w := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have h1 := hx (Fin.succ ⟨k, by omega⟩)
      have h2 : (Fin.succ ⟨k, by omega⟩ : Fin (q + 2)) + 1 = Fin.succ ⟨k + 1, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; change k + 1 < q + 1; omega)]
        rfl
      rw [h2, ← hM ⟨k, by omega⟩] at h1
      change (holonomy M k).linearIsometryEquiv
        ((M k).linearIsometryEquiv (x (Fin.succ ⟨k + 1, by omega⟩))) = w
      rw [h1]
      exact ih (by omega)
  have hfix : (holonomy M (q + 1)).linearIsometryEquiv w = w := by
    have h1 := hx (Fin.last (q + 1))
    rw [Fin.last_add_one, ← Fin.succ_last, ← hM (Fin.last q), Fin.val_last, hx0] at h1
    change (holonomy M q).linearIsometryEquiv ((M q).linearIsometryEquiv w) = w
    rw [h1]
    exact hchain q le_rfl
  obtain ⟨r, hr⟩ := exists_smul_of_fixed closed h hK hO hlaw hU
    (fun j hj => hcontact ⟨j, hj⟩) hfix
  refine ⟨r, funext fun i => ?_⟩
  change x i = r • I.dir i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hx0, I.dir_zero, ← hd, ← hr]
  · have h1 := hchain j (by have := j.isLt; omega)
    apply (holonomy M j).linearIsometryEquiv.injective
    rw [show Fin.succ ⟨(j : ℕ), _⟩ = j.succ from rfl] at h1
    rw [h1, map_smul, ← hdir j, hU.holonomy_dir, hr]

end HearingTetrahedra.Wave.ImageEvaluation
