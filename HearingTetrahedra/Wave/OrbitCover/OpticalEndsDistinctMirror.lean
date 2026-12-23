import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctFlow

/-!
# Rays that run back on themselves

An unfolded closed ray `y` with `y (θ - s) = y s` turns back at the time `θ / 2`. Displacements at
the start come back at the time `θ` changed by an isometric involution that reverses the direction
of the ray. The turn at `θ / 2` lies on at most two faces, so the involution fixes a nonzero vector
normal to the ray. The same holds for `θ + L`, and the two involutions compose to the return of
the period. A vector normal to the ray that is fixed by the return therefore gives a normal vector
fixed by the return and by both involutions, and the rays displaced along it run back on
themselves too.
-/

noncomputable section

open Set Filter
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.OrbitCover

/-- In space at most two vectors have a common nonzero normal. -/
theorem exists_normal_of_card_le_two (S : Finset Point) (hS : S.card ≤ 2) :
    ∃ u : Point, u ≠ 0 ∧ ∀ g ∈ S, ⟪g, u⟫ = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ (S : Set Point)) ≤ 2 :=
    (finrank_span_finset_le_card S).trans hS
  have h2 : (Submodule.span ℝ (S : Set Point))ᗮ ≠ ⊥ := by
    intro h3
    rw [Submodule.orthogonal_eq_bot_iff] at h3
    rw [h3, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  exact ⟨u, hu0, fun g hg => (Submodule.mem_orthogonal _ u).mp hu g (Submodule.subset_span hg)⟩

/-- In space the vectors normal to two orthogonal directions are proportional. -/
theorem exists_smul_of_normal {d e a x : Point} (hd : d ≠ 0) (he : e ≠ 0) (ha : a ≠ 0)
    (hde : ⟪d, e⟫ = 0) (hda : ⟪d, a⟫ = 0) (hea : ⟪e, a⟫ = 0) (hdx : ⟪d, x⟫ = 0)
    (hex : ⟪e, x⟫ = 0) : ∃ r : ℝ, x = r • a := by
  set r := ⟪a, x⟫ / ‖a‖ ^ 2 with hr
  refine ⟨r, ?_⟩
  by_contra hcon
  have hx : x - r • a ≠ 0 := sub_ne_zero.mpr hcon
  have hn : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hax : ⟪a, x - r • a⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hr,
      div_mul_cancel₀ _ hn, sub_self]
  have hdx' : ⟪d, x - r • a⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hdx, hda, mul_zero, sub_zero]
  have hex' : ⟪e, x - r • a⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hex, hea, mul_zero, sub_zero]
  have hli : LinearIndependent ℝ ![d, e, a, x - r • a] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
    · intro i
      fin_cases i
      exacts [hd, he, ha, hx]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | (rw [real_inner_comm]; assumption)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at h1
  omega

/-- **Two involutions of the normal plane.** Two isometric involutions that reverse `d` and fix
nonzero vectors normal to `d` have a common fixed vector normal to `d` as soon as they agree on
one nonzero normal vector. -/
theorem exists_common_fixed {A B : Point ≃ₗᵢ[ℝ] Point} {d e a b : Point} (hd : d ≠ 0)
    (hAd : A d = -d) (hA : ∀ w, A (A w) = w) (hB : ∀ w, B (B w) = w)
    (ha : a ≠ 0) (hda : ⟪d, a⟫ = 0) (hAa : A a = a) (hb : b ≠ 0) (hdb : ⟪d, b⟫ = 0)
    (hBb : B b = b) (he : e ≠ 0) (hde : ⟪d, e⟫ = 0) (hAB : A e = B e) :
    ∃ x : Point, x ≠ 0 ∧ ⟪d, x⟫ = 0 ∧ A x = x ∧ B x = x := by
  by_cases h0 : e + A e = 0
  · have hAe : A e = -e := (neg_eq_of_add_eq_zero_right h0).symm
    have hea : ⟪e, a⟫ = 0 := by
      have h1 := A.inner_map_map e a
      rw [hAe, hAa, inner_neg_left] at h1
      linarith
    have heb : ⟪e, b⟫ = 0 := by
      have h1 := B.inner_map_map e b
      rw [← hAB, hAe, hBb, inner_neg_left] at h1
      linarith
    obtain ⟨r, rfl⟩ := exists_smul_of_normal hd he hb hde hdb heb hda hea
    exact ⟨r • b, ha, hda, hAa, by rw [map_smul, hBb]⟩
  · refine ⟨e + A e, h0, ?_, ?_, ?_⟩
    · have h1 := A.inner_map_map d e
      rw [hAd, inner_neg_left, hde] at h1
      rw [inner_add_right, hde]
      linarith
    · rw [map_add, hA, add_comm]
    · rw [map_add]
      conv_lhs => rw [← hAB, hAB, hB]
      rw [hAB, add_comm]

variable {v : Fin 4 → Point} {y : ℝ → Point} {L ρ : ℝ} {n : ℕ} {τ : ℕ → ℝ} {d : ℕ → Point}
  {M : ℕ → Point ≃ᵃⁱ[ℝ] Point} {c : ℕ → Point}

namespace FlowRoom

private theorem direction_ne_zero (h : Unfolding v y L n τ d M c) (j : ℕ) : d j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)

private theorem norm_zero_lt (hr : FlowRoom v y τ c ρ) : ‖(0 : Point)‖ < ρ := by
  rw [norm_zero]
  exact hr.radius

/-- At the beginning the displaced path is the displaced line. -/
theorem flow_start (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) : ∃ r > 0, ∀ w : Point, ‖w‖ < ρ → ∀ s ∈ Ico 0 r,
      moved v y τ d M c w s = y 0 + w + s • d 0 := by
  obtain ⟨r, hr0, hs⟩ := flow_near_start h hv hr 0
  refine ⟨r, hr0, fun w hw s h1 => ?_⟩
  have h2 := (hs w hw s (by rw [abs_of_nonneg h1.1]; exact h1.2)
    (by rw [h.zero]; linarith [h1.1])).1
  rw [h.zero, zero_add] at h2
  rw [h2]
  change (1 : Point ≃ᵃⁱ[ℝ] Point)⁻¹ _ = _
  rw [inv_one]
  rfl

/-- **The involution of a ray that runs back on itself.** -/
theorem exists_mirror (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ)
    (hsub : ∀ j x, (∀ k, 0 ≤ bary v k x) → contactFaces v x ⊆ contactFaces v (c j) → HasChart v x)
    {θ : ℝ} (hθ : 0 < θ) (hsymm : ∀ s, y (θ - s) = y s) :
    ∃ A : Point ≃ₗᵢ[ℝ] Point, ∃ r > 0, r ≤ ρ ∧ A (d 0) = -d 0 ∧ (∀ w, A (A w) = w) ∧
      (∀ w, ‖w‖ < r → ∀ s ∈ Icc 0 θ, moved v y τ d M c w (θ - s) = moved v y τ d M c (A w) s) ∧
      ∀ w, ‖w‖ < r → moved v y τ d M c w θ = y 0 + A w := by
  have hyθ : y θ = y 0 := by simpa using hsymm 0
  have hin : ∀ k, 0 < bary v k (y θ) := by
    have h0 := h.inside 0
    rw [h.zero] at h0
    rwa [hyθ]
  obtain ⟨G, r, hr0, hrρ, hrθ, hG⟩ := exists_flow_motion h hv hr hθ hin
  obtain ⟨r', hr0', hstart⟩ := flow_start h hv hr
  set A := G.linearIsometryEquiv with hA
  have h0ρ := norm_zero_lt hr
  have h0r : ‖(0 : Point)‖ < r := by rwa [norm_zero]
  have hGθ : G (y 0 + θ • d 0) = y 0 := by
    have h1 := hG 0 h0r θ ⟨by linarith, by linarith⟩
    rw [flow_zero h hv hr hθ.le, hyθ, add_zero] at h1
    exact h1.symm
  have hdir : A (d 0) = -d 0 := by
    obtain ⟨s, hs0, hsr, hsr'⟩ : ∃ s : ℝ, 0 < s ∧ s < r ∧ s < r' :=
      ⟨min r r' / 2, by positivity, by linarith [min_le_left r r', lt_min hr0 hr0'],
        by linarith [min_le_right r r', lt_min hr0 hr0']⟩
    have h1 := hG 0 h0r (θ - s) ⟨by linarith, by linarith⟩
    have h2 := hstart 0 h0ρ s ⟨hs0.le, hsr'⟩
    rw [flow_zero h hv hr hs0.le] at h2
    rw [flow_zero h hv hr (by linarith), hsymm, h2, add_zero,
      show y 0 + (θ - s) • d 0 = y 0 + θ • d 0 + (-s) • d 0 by module, motion_add, hGθ,
      map_smul] at h1
    have h3 := add_left_cancel h1
    have h4 : s • (A (d 0) + d 0) = 0 := by
      rw [smul_add, h3]
      module
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h4).resolve_left hs0.ne')
  have hnear {w : Point} (hw : ‖w‖ < r) {s : ℝ} (hs : s ∈ Ico 0 r) :
      moved v y τ d M c w (θ - s) = y 0 + A w + s • d 0 := by
    rw [hG w hw (θ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      show y 0 + w + (θ - s) • d 0 = y 0 + θ • d 0 + (w + (-s) • d 0) by module, motion_add, hGθ,
      map_add, map_smul, ← hA, hdir]
    module
  have hflow {w : Point} (hw : ‖w‖ < r) : EqOn (fun s => moved v y τ d M c w (θ - s))
      (moved v y τ d M c (A w)) (Icc 0 θ) := by
    have hwρ := hw.trans_le hrρ
    have hAρ : ‖A w‖ < ρ := by rwa [A.norm_map]
    have hη : 0 < min r r' / 2 := by positivity
    refine eqOn_of_foldGerm (v := v) hη ?_ ?_ (fun t ht => ?_) (fun t ht => ?_) fun s hs => ?_
    · refine (continuousOn_flow h hv hr hwρ).comp (by fun_prop) fun s hs => ?_
      exact sub_nonneg.mpr hs.2
    · exact (continuousOn_flow h hv hr hAρ).mono fun s hs => hs.1
    · have ht' : 0 < θ - t := by linarith [ht.2]
      have h1 := foldGerm_flow h hv hr hsub hwρ ht'
      have hins : ∀ s ≥ 0, ∀ k, 0 ≤ bary v k (moved v y τ d M c w s) := fun s hs => by
        obtain ⟨j, h1, h2⟩ := exists_piece h hs
        exact (flow_faces h hv hr hwρ j ⟨h1, h2.le⟩).1
      have hch : HasChart v (moved v y τ d M c w (θ - t)) := by
        obtain ⟨j, h1, h2⟩ := exists_piece h ht'.le
        exact hsub j _ (flow_faces h hv hr hwρ j ⟨h1, h2.le⟩).1
          (flow_faces h hv hr hwρ j ⟨h1, h2.le⟩).2
      have h2 := FoldGerm.reverse hv (η := θ - t) ht' hch
        (fun s hs => hins s (by linarith [hs.1])) h1
      have h3 := FoldGerm.shift (z := fun s => moved v y τ d M c w (-s)) (t := t) (a := -θ)
        (by rwa [show t + -θ = -(θ - t) by ring])
      refine h3.congr (Eventually.of_forall fun s => ?_)
      rw [show -(s + -θ) = θ - s by ring]
    · exact foldGerm_flow h hv hr hsub hAρ ht.1
    · rw [zero_add] at hs
      have h1 : min r r' / 2 < min r r' := by linarith
      have h2 := hs.2.trans_lt h1
      change moved v y τ d M c w (θ - s) = _
      rw [hnear hw ⟨hs.1, h2.trans_le (min_le_left _ _)⟩,
        hstart (A w) hAρ s ⟨hs.1, h2.trans_le (min_le_right _ _)⟩]
  have hend {w : Point} (hw : ‖w‖ < r) : moved v y τ d M c w θ = y 0 + A w := by
    have h1 := hnear hw (s := 0) ⟨le_rfl, hr0⟩
    rwa [sub_zero, zero_smul, add_zero] at h1
  refine ⟨A, r, hr0, hrρ, hdir, fun w => ?_, fun w hw => hflow hw, fun w hw => hend hw⟩
  -- the involution, first for small vectors
  have small {x : Point} (hx : ‖x‖ < r) : A (A x) = x := by
    have h1 := hflow hx (x := θ) ⟨hθ.le, le_rfl⟩
    have h2 := hstart x (hx.trans_le hrρ) 0 ⟨le_rfl, hr0'⟩
    change moved v y τ d M c x (θ - θ) = _ at h1
    rw [sub_self, h2, hend (by rwa [A.norm_map]), zero_smul, add_zero] at h1
    exact (add_left_cancel h1).symm
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ‖b • w‖ < r := by
    refine ⟨r / (2 * (‖w‖ + 1)), by positivity, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  have h1 := small hb
  rw [map_smul, map_smul] at h1
  exact smul_right_injective Point hb0.ne' h1

/-- After a period the displaced path starts again, with the displacement moved by the return. -/
theorem flow_add_period (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ) {w : Point} (hw : ‖w‖ < ρ) {s : ℝ} (hs : 0 ≤ s) :
    moved v y τ d M c w (s + L) =
      moved v y τ d M c ((holonomy M n).linearIsometryEquiv.symm w) s := by
  obtain ⟨j, h1, h2⟩ := exists_piece h hs
  set N := holonomy M n with hN
  have hNd : N.linearIsometryEquiv (d 0) = d 0 := by
    have h3 := h.holonomy_dir n
    have h4 := h.dir_period 0
    rw [zero_add] at h4
    rwa [h4] at h3
  have hw' : ‖N.linearIsometryEquiv.symm w‖ < ρ := by rwa [LinearIsometryEquiv.norm_map]
  have h3 : τ (n + j) = τ j + L := by rw [add_comm n j, h.time_period]
  have h4 : τ (n + j + 1) = τ (j + 1) + L := by
    rw [show n + j + 1 = j + 1 + n by omega, h.time_period]
  have h5 : c (n + j) = c j := by rw [add_comm n j, h.center_period]
  rw [flow_on h hv hr hw (n + j) (s := s + L) ⟨by linarith, by linarith⟩,
    flow_on h hv hr hw' j ⟨h1, h2.le⟩, h5, holonomy_add h.motion_period, mul_inv_rev]
  change fold v (c j) ((holonomy M j)⁻¹ (N⁻¹ (y 0 + w + (s + L) • d 0))) = _
  congr 2
  have h6 : N (y 0 + N.linearIsometryEquiv.symm w + s • d 0) = y 0 + w + (s + L) • d 0 := by
    rw [motion_add, motion_add, map_smul, hNd, h.holonomy_return,
      LinearIsometryEquiv.apply_symm_apply]
    module
  rw [← h6]
  change (N⁻¹ * N) _ = _
  rw [inv_mul_cancel]
  rfl

private theorem linear_fixes (hv : AffineIndependent ℝ v) {J : Finset Face} {w : Point}
    (hw : ∀ k ∈ J, ⟪grad v k, w⟫ = 0) {N : Point ≃ᵃⁱ[ℝ] Point} (hN : N ∈ contactGroup v J) :
    N.linearIsometryEquiv w = w := by
  have key : ∀ x, N (x + w) = N x + w := by
    induction hN using Subgroup.closure_induction with
    | mem F hF =>
      obtain ⟨k, hk, rfl⟩ := hF
      intro x
      rw [faceReflect_formula hv, faceReflect_formula hv, ImageEvaluation.bary_add, hw k hk, add_zero]
      abel
    | one => exact fun _ => rfl
    | mul F G _ _ hF hG =>
      intro x
      change F (G (x + w)) = F (G x) + w
      rw [hG, hF]
    | inv F _ hF =>
      intro x
      have h1 : F (F⁻¹ x + w) = x + w := by
        rw [hF]
        change (F * F⁻¹) x + w = x + w
        rw [mul_inv_cancel]
        rfl
      have h2 := congrArg (F⁻¹ : Point ≃ᵃⁱ[ℝ] Point) h1
      have h3 : ∀ a, F⁻¹ (F a) = a := fun a => by
        change (F⁻¹ * F) a = a
        rw [inv_mul_cancel]
        rfl
      rw [h3] at h2
      exact h2.symm
  have h := key 0
  rw [motion_add] at h
  exact add_left_cancel h

/-- **The turn fixes a normal vector.** -/
theorem exists_fixed_normal (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ)
    (hsub : ∀ j x, (∀ k, 0 ≤ bary v k x) → contactFaces v x ⊆ contactFaces v (c j) → HasChart v x)
    {θ : ℝ} (hθ : 0 < θ) (hsymm : ∀ s, y (θ - s) = y s)
    (hcard : ∀ t, (contactFaces v (y t)).card ≤ 2)
    (htr : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, ∀ k, 0 < bary v k (y s))
    {A : Point ≃ₗᵢ[ℝ] Point} {r : ℝ} (hr0 : 0 < r) (hrρ : r ≤ ρ) (hAd : A (d 0) = -d 0)
    (hflow : ∀ w, ‖w‖ < r → ∀ s ∈ Icc 0 θ,
      moved v y τ d M c w (θ - s) = moved v y τ d M c (A w) s) :
    ∃ a : Point, a ≠ 0 ∧ ⟪d 0, a⟫ = 0 ∧ A a = a := by
  set T := θ / 2 with hT
  have hT0 : 0 < T := by positivity
  have hins : ∀ s ≥ 0, ∀ k, 0 ≤ bary v k (y s) := fun s hs => by
    obtain ⟨j, h1, h2⟩ := exists_piece h hs
    rw [← flow_zero h hv hr hs]
    exact (flow_faces h hv hr (norm_zero_lt hr) j ⟨h1, h2.le⟩).1
  -- the piece that arrives at the turn
  obtain ⟨j, hj1, hj2⟩ : ∃ j, τ j < T ∧ T ≤ τ (j + 1) := by
    obtain ⟨j, h1, h2⟩ := exists_piece h hT0.le
    rcases h1.lt_or_eq with hlt | heq
    · exact ⟨j, hlt, h2.le⟩
    · rcases j with - | j
      · rw [h.zero] at heq
        linarith
      · exact ⟨j, by rw [← heq]; exact h.mono j, heq.ge⟩
  have hchT : HasChart v (y T) := by
    rw [← flow_zero h hv hr hT0.le]
    have h1 := flow_faces h hv hr (norm_zero_lt hr) j ⟨hj1.le, hj2⟩
    exact hsub j _ h1.1 h1.2
  obtain ⟨q, δ, hδ, hleft, hright⟩ : FoldGerm v y T := by
    refine (foldGerm_flow h hv hr hsub (norm_zero_lt hr) hT0).congr ?_
    filter_upwards [lt_mem_nhds hT0] with s hs
    exact (flow_zero h hv hr hs.le).symm
  -- a normal vector of the path tangent to the faces at the turn
  obtain ⟨u, hu0, hug, huq⟩ : ∃ u : Point, u ≠ 0 ∧ (∀ k ∈ contactFaces v (y T), ⟪grad v k, u⟫ = 0) ∧
      ⟪q, u⟫ = 0 := by
    classical
    have hc := hcard T
    rcases Nat.lt_or_ge (contactFaces v (y T)).card 2 with hlt | hge
    · obtain ⟨u, hu0, hu⟩ := exists_normal_of_card_le_two
        (insert q ((contactFaces v (y T)).image (grad v)))
        ((Finset.card_insert_le _ _).trans (by
          have := Finset.card_image_le (s := contactFaces v (y T)) (f := grad v)
          omega))
      exact ⟨u, hu0, fun k hk => hu _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)),
        hu _ (Finset.mem_insert_self _ _)⟩
    · obtain ⟨u, hu0, hu⟩ := exists_normal_of_card_le_two
        ((contactFaces v (y T)).image (grad v)) (Finset.card_image_le.trans hc)
      have hug : ∀ k ∈ contactFaces v (y T), ⟪grad v k, u⟫ = 0 := fun k hk =>
        hu _ (Finset.mem_image_of_mem _ hk)
      refine ⟨u, hu0, hug, ?_⟩
      obtain ⟨I, U, f, hchart⟩ := hchT
      obtain ⟨⟨N, hN, hNe⟩, -⟩ := fold_spec hv hchart (y T + δ • q)
      have hNT : N (y T) = y T := motion_fixes hchart hN
      have h1 := hright (T + δ) ⟨by linarith, le_rfl⟩
      have h2 := hleft (T - δ) ⟨le_rfl, by linarith⟩
      have h3 : y (T + δ) = y (T - δ) := by
        rw [← hsymm (T - δ)]
        congr 1
        rw [hT]
        ring
      rw [add_sub_cancel_left, ← hNe, motion_add, hNT, map_smul, h3, h2] at h1
      have h4 := add_left_cancel h1
      have h5 : N.linearIsometryEquiv q = -q := by
        have h6 : δ • (N.linearIsometryEquiv q + q) = 0 := by
          rw [smul_add, ← h4]
          module
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h6).resolve_left hδ.ne')
      have h6 := N.linearIsometryEquiv.inner_map_map q u
      rw [h5, linear_fixes hv hug hN, inner_neg_left] at h6
      linarith
  -- an interior time before the turn
  obtain ⟨s₀, hs₀, hin₀⟩ := htr (max (τ j) (T - δ)) T (max_lt hj1 (by linarith))
  have hs1 : τ j < s₀ := (le_max_left _ _).trans_lt hs₀.1
  have hs2 : T - δ < s₀ := (le_max_right _ _).trans_lt hs₀.1
  have hs3 : s₀ < T := hs₀.2
  have hs4 : 0 < s₀ := by
    have h1 : 0 ≤ τ j := by
      rw [← h.zero]
      exact (strictMono_nat_of_lt_succ h.mono).monotone (Nat.zero_le j)
    linarith
  have hline : ∀ s ∈ Icc s₀ T, y s = y T + (s - T) • q := fun s hs =>
    hleft s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨P, r₁, hr1, hr1ρ, hr1s, hP⟩ := exists_flow_motion h hv hr hs4 hin₀
  have h0r₁ : ‖(0 : Point)‖ < r₁ := by rwa [norm_zero]
  have hPy : ∀ s ∈ Ioo (s₀ - r₁) (s₀ + r₁), y s = P (y 0 + s • d 0) := fun s hs => by
    have h1 := hP 0 h0r₁ s hs
    rwa [flow_zero h hv hr (by linarith [hs.1]), add_zero] at h1
  have hPw {w : Point} (hw : ‖w‖ < r₁) {s : ℝ} (hs : s ∈ Ioo (s₀ - r₁) (s₀ + r₁)) :
      moved v y τ d M c w s = y s + P.linearIsometryEquiv w := by
    rw [hP w hw s hs, hPy s hs, add_right_comm, motion_add]
  have hPd : P.linearIsometryEquiv (d 0) = q := by
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m < r₁ ∧ s₀ + m ≤ T :=
      ⟨min (r₁ / 2) (T - s₀), lt_min (by positivity) (by linarith),
        (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (r₁ / 2) (T - s₀)]⟩
    have h1 := hPy (s₀ + m) ⟨by linarith, by linarith⟩
    rw [add_smul, ← add_assoc, motion_add, ← hPy s₀ ⟨by linarith, by linarith⟩, map_smul,
      hline _ ⟨by linarith, hm2⟩, hline s₀ ⟨le_rfl, hs3.le⟩] at h1
    have h2 : m • (P.linearIsometryEquiv (d 0) - q) = 0 := by
      linear_combination (norm := module) -h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left hm0.ne')
  -- the displaced path arrives parallel to the path
  have hsmall : ∃ b : ℝ, 0 < b ∧ b * ‖u‖ < min r r₁ ∧
      (∀ k, 0 < bary v k (y s₀) + b * ⟪grad v k, u⟫) ∧
      ∀ k, 0 ≤ bary v k (y T) + b * ⟪grad v k, u⟫ := by
    have lim (x g : ℝ) : Tendsto (fun b : ℝ => x + b * g) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Continuous fun b : ℝ => x + b * g := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have e1 : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 + b * ‖u‖ < min r r₁ :=
      (lim 0 ‖u‖).eventually (gt_mem_nhds (lt_min hr0 hr1))
    have e2 : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ k, 0 < bary v k (y s₀) + b * ⟪grad v k, u⟫ :=
      Filter.eventually_all.mpr fun k => (lim _ _).eventually (lt_mem_nhds (hin₀ k))
    have e3 : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ bary v k (y T) + b * ⟪grad v k, u⟫ := by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k ∈ contactFaces v (y T)
      · refine Eventually.of_forall fun b => ?_
        rw [hug k hk, mul_zero, add_zero]
        exact hins T hT0.le k
      · have h1 : 0 < bary v k (y T) :=
          (hins T hT0.le k).lt_of_ne' fun h2 => hk (by simpa [contactFaces] using h2)
        exact ((lim _ _).eventually (lt_mem_nhds h1)).mono fun b hb => hb.le
    obtain ⟨b, ⟨⟨hb1, hb2⟩, hb3⟩, hb0⟩ :=
      (((e1.and e2).and e3).and eventually_mem_nhdsWithin).exists
    rw [zero_add] at hb1
    exact ⟨b, hb0, hb1, hb2, hb3⟩
  obtain ⟨b, hb0, hbr, hb1, hb2⟩ := hsmall
  set a := P.linearIsometryEquiv.symm u with ha
  have hPa : P.linearIsometryEquiv a = u := P.linearIsometryEquiv.apply_symm_apply u
  have hda : ⟪d 0, a⟫ = 0 := by
    rw [← P.linearIsometryEquiv.inner_map_map, hPd, hPa]
    exact huq
  have hna : ‖b • a‖ < min r r₁ := by
    rwa [norm_smul, Real.norm_of_nonneg hb0.le, ha, LinearIsometryEquiv.norm_map]
  have hw1 : ‖b • a‖ < r := hna.trans_le (min_le_left _ _)
  have hw2 : ‖b • a‖ < r₁ := hna.trans_le (min_le_right _ _)
  have hwρ : ‖b • a‖ < ρ := hw1.trans_le hrρ
  have hbary (k : Fin 4) (x w : Point) : bary v k (x + b • w) = bary v k x + b * ⟪grad v k, w⟫ := by
    have h1 := bary_sub v k (x + b • w) x
    rw [add_sub_cancel_left, real_inner_smul_right] at h1
    linarith
  have hpos : ∀ s ∈ Ico s₀ T, ∀ k, 0 < bary v k (y s + b • u) := fun s hs k => by
    have h1 : 0 < T - s₀ := by linarith
    have h2 : y s + b • u = ((T - s) / (T - s₀)) • (y s₀ + b • u) +
        ((s - s₀) / (T - s₀)) • (y T + b • u) := by
      rw [hline s ⟨hs.1, hs.2.le⟩, hline s₀ ⟨le_rfl, hs3.le⟩]
      match_scalars <;> field_simp <;> ring
    have h3 : (T - s) / (T - s₀) + (s - s₀) / (T - s₀) = 1 := by
      field_simp
      ring
    rw [h2, bary_combination k _ _ h3, hbary, hbary]
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (by linarith [hs.2]) h1) (hb1 k))
      (mul_nonneg (div_nonneg (by linarith [hs.1]) h1.le) (hb2 k))
  have harrive : moved v y τ d M c (b • a) T = y T + b • u := by
    have h1 : EqOn (moved v y τ d M c (b • a)) (fun s => y T + b • u + (s - T) • q) (Icc s₀ T) := by
      have hval : ∀ s ∈ Icc s₀ T, y T + b • u + (s - T) • q = y s + b • u := fun s hs => by
        rw [hline s hs]
        abel
      obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m < r₁ ∧ s₀ + m ≤ T :=
        ⟨min (r₁ / 2) (T - s₀), lt_min (by positivity) (by linarith),
          (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (r₁ / 2) (T - s₀)]⟩
      refine eqOn_of_foldGerm (v := v) hm0 ?_ (by fun_prop) (fun t ht => ?_)
        (fun t ht => ?_) fun s hs => ?_
      · exact (continuousOn_flow h hv hr hwρ).mono fun s hs => hs4.le.trans hs.1
      · exact foldGerm_flow h hv hr hsub hwρ (hs4.trans ht.1)
      · have hη : 0 < min (t - s₀) ((T - t) / 2) :=
          lt_min (by linarith [ht.1]) (by linarith [ht.2])
        have hI : ∀ s ∈ Icc (t - min (t - s₀) ((T - t) / 2)) (t + min (t - s₀) ((T - t) / 2)),
            s ∈ Ico s₀ T := fun s hs =>
          ⟨by linarith [hs.1, min_le_left (t - s₀) ((T - t) / 2)],
            by linarith [hs.2, min_le_right (t - s₀) ((T - t) / 2), ht.2]⟩
        have hin : ∀ s ∈ Ico s₀ T, ∀ k, 0 < bary v k (y T + b • u + (s - T) • q) := fun s hs => by
          rw [hval s ⟨hs.1, hs.2.le⟩]
          exact hpos s hs
        have hint := hin t ⟨ht.1.le, ht.2⟩
        refine foldGerm_of_straight hv hη (hsub j _ (fun k => (hint k).le) fun k hk => ?_)
          (fun s hs k => (hin s (hI s hs) k).le) (e := q) fun s _ => ?_
        · exact absurd (by simpa [contactFaces] using hk) (hint k).ne'
        · module
      · rw [hval s ⟨hs.1, hs.2.trans hm2⟩, hPw hw2 ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          map_smul, hPa]
    have h2 := h1 (x := T) ⟨hs3.le, le_rfl⟩
    change _ = y T + b • u + (T - T) • q at h2
    rwa [sub_self, zero_smul, add_zero] at h2
  -- the reversed path arrives at the same point
  have hAw : ‖A (b • a)‖ < r := by rwa [A.norm_map]
  have hAw2 : ‖A (b • a)‖ < r₁ := by rwa [A.norm_map]
  have harrive' : moved v y τ d M c (A (b • a)) T = y T + b • u := by
    rw [← hflow (b • a) hw1 T ⟨hT0.le, by rw [hT]; linarith⟩, ← harrive]
    congr 1
    rw [hT]
    ring
  set x := P.linearIsometryEquiv (A (b • a)) with hx
  have hxq : ⟪q, x⟫ = 0 := by
    have h1 := A.inner_map_map (d 0) (b • a)
    rw [hAd, inner_neg_left, real_inner_smul_right, hda, mul_zero] at h1
    rw [← hPd, hx, LinearIsometryEquiv.inner_map_map]
    linarith
  have hdist := dist_flow_le h hv hr (hAw.trans_le hrρ) j (s := s₀) (t := T)
    ⟨hs1.le, hs3.le.trans hj2⟩ ⟨hj1.le, hj2⟩
  rw [harrive', hPw hAw2 ⟨by linarith, by linarith⟩, ← hx, hline s₀ ⟨le_rfl, hs3.le⟩, dist_eq_norm,
    show y T + (s₀ - T) • q + x - (y T + b • u) = (s₀ - T) • q + (x - b • u) by abel] at hdist
  have hqn : ‖q‖ = 1 := by rw [← hPd, LinearIsometryEquiv.norm_map, h.norm]
  have horth : ⟪(s₀ - T) • q, x - b • u⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, hxq, huq]
    ring
  have hsq := norm_add_sq_real ((s₀ - T) • q) (x - b • u)
  rw [horth, norm_smul, hqn, mul_one, Real.norm_eq_abs, mul_zero, add_zero] at hsq
  have h1 : ‖x - b • u‖ ^ 2 ≤ 0 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    linarith
  have h2 : x = b • u := by
    have h3 : ‖x - b • u‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  refine ⟨a, fun h0 => hu0 ?_, hda, ?_⟩
  · rw [← hPa, h0, map_zero]
  · have h3 : P.linearIsometryEquiv (A (b • a)) = P.linearIsometryEquiv (b • a) := by
      rw [← hx, h2, map_smul, hPa]
    have h4 := P.linearIsometryEquiv.injective h3
    rw [map_smul] at h4
    exact smul_right_injective Point hb0.ne' h4

/-- **A normal vector fixed by all turns.** If the return fixes a nonzero vector normal to a ray
that runs back on itself, it fixes one for which the displaced paths run back on themselves. -/
theorem exists_mirror_fixed (h : Unfolding v y L n τ d M c) (hv : AffineIndependent ℝ v)
    (hr : FlowRoom v y τ c ρ)
    (hsub : ∀ j x, (∀ k, 0 ≤ bary v k x) → contactFaces v x ⊆ contactFaces v (c j) → HasChart v x)
    {θ : ℝ} (hθ : 0 < θ) (hsymm : ∀ s, y (θ - s) = y s)
    (hcard : ∀ t, (contactFaces v (y t)).card ≤ 2)
    (htr : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, ∀ k, 0 < bary v k (y s))
    {e : Point} (he : e ≠ 0) (hde : ⟪d 0, e⟫ = 0)
    (hfix : (holonomy M n).linearIsometryEquiv e = e) :
    ∃ x : Point, x ≠ 0 ∧ ⟪d 0, x⟫ = 0 ∧ (holonomy M n).linearIsometryEquiv x = x ∧
      ∃ r > 0, r ≤ ρ ∧ ∀ b : ℝ, ‖b • x‖ < r → ∀ s ∈ Icc 0 (θ + L),
        moved v y τ d M c (b • x) (θ + L - s) = moved v y τ d M c (b • x) s := by
  have hL := h.pos
  have hsymm' : ∀ s, y (θ + L - s) = y s := fun s => by
    rw [show θ + L - s = θ - s + L by ring, h.periodic, hsymm]
  obtain ⟨A, r, hr0, hrρ, hAd, hAA, hAf, hAθ⟩ := exists_mirror h hv hr hsub hθ hsymm
  obtain ⟨B, r', hr0', hrρ', hBd, hBB, hBf, hBθ⟩ :=
    exists_mirror h hv hr hsub (add_pos hθ hL) hsymm'
  obtain ⟨a, ha, hda, hAa⟩ := exists_fixed_normal h hv hr hsub hθ hsymm hcard htr hr0 hrρ hAd hAf
  obtain ⟨b, hb, hdb, hBb⟩ := exists_fixed_normal h hv hr hsub (add_pos hθ hL) hsymm' hcard htr
    hr0' hrρ' hBd hBf
  set N := (holonomy M n).linearIsometryEquiv with hN
  have hcomp (w : Point) : B w = A (N.symm w) := by
    obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ‖m • w‖ < min r r' := by
      have h1 : 0 < min r r' := lt_min hr0 hr0'
      refine ⟨min r r' / (2 * (‖w‖ + 1)), by positivity, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    have hm1 := hm.trans_le (min_le_left _ _)
    have hm2 := hm.trans_le (min_le_right _ _)
    have h1 := hBθ (m • w) hm2
    rw [flow_add_period h hv hr (hm1.trans_le hrρ) hθ.le, ← hN,
      hAθ _ (by rwa [LinearIsometryEquiv.norm_map])] at h1
    have h2 := add_left_cancel h1
    rw [map_smul, map_smul, map_smul] at h2
    exact (smul_right_injective Point hm0.ne' h2).symm
  have hsymmfix {x : Point} (hx : N x = x) : N.symm x = x := by
    conv_lhs => rw [← hx]
    exact N.symm_apply_apply x
  obtain ⟨x, hx0, hdx, hAx, hBx⟩ := exists_common_fixed (direction_ne_zero h 0) hAd hAA hBB ha hda
    hAa hb hdb hBb he hde (by rw [hcomp, hsymmfix hfix])
  refine ⟨x, hx0, hdx, ?_, r', hr0', hrρ', fun m hm s hs => ?_⟩
  · have h1 := hcomp x
    rw [hBx] at h1
    have h2 : A (N.symm x) = A x := by rw [← h1, hAx]
    have h3 := A.injective h2
    conv_lhs => rw [← h3]
    exact N.apply_symm_apply x
  · rw [hBf (m • x) hm s hs, map_smul, hBx]

end FlowRoom

end HearingTetrahedra.Wave.OrbitCover
