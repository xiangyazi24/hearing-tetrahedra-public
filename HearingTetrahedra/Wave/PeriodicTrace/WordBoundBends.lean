import HearingTetrahedra.Wave.PeriodicTrace.WordBoundMotion
import HearingTetrahedra.Wave.PeriodicTrace.WordBoundFaceMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform bound on the bends of compressed rays

A bend time of a path is a time near which the path is not affine. For a tetrahedron the number
of bend times of a normalized compressed ray in a time interval `[0,B]` is bounded in terms of
`B` alone.  The proof is an induction on the set of faces the ray meets: the direction of the
projected displacement from a common point of these faces turns by less than a straight angle,
and while it turns little one of the faces is not met.
-/

noncomputable section

namespace HearingTetrahedra.Wave.PeriodicTrace

open Filter Set
open TetraGram hiding volume
open FourFacePaths CompressedRays OrbitCover
open scoped Topology RealInnerProductSpace ContDiff BigOperators

variable {v : Tet} {Γ : ℝ → Phase v} {J : Finset Face}

/-- The path is not affine near the time `t`. -/
def Bent (y : ℝ → Point) (t : ℝ) : Prop :=
  ¬ ∃ x u : Point, ∀ᶠ s in 𝓝 t, y s = x + s • u

/-- A vector of the gradient span pairs nontrivially, with a uniform lower bound, with one
of the gradients. -/
theorem exists_grad_pairing_bound (v : Tet) (hJ : J.Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ gradSpan v J, ‖u‖ = 1 → ∃ k ∈ J, ε ≤ |⟪grad v k, u⟫| := by
  classical
  let f : Point → ℝ := fun u => ∑ k ∈ J, |⟪grad v k, u⟫|
  have hf : Continuous f := continuous_finsetSum _ fun k _ =>
    (continuous_const.inner continuous_id).abs
  let S : Set Point := Metric.sphere 0 1 ∩ (gradSpan v J : Set Point)
  have hS : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hpos : ∀ u ∈ S, 0 < f u := by
    intro u hu
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun h => ?_
    have h0 : ∀ k ∈ J, ⟪grad v k, u⟫ = 0 := fun k hk =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h.symm k hk)
    have horth : u ∈ (gradSpan v J)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨k, hk, rfl⟩ := hx
          exact h0 k hk
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    have hu0 : u = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hu.2 horth)
    have h1 := hu.1
    rw [hu0, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨c, hc, hcf⟩ : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ S, c ≤ f u := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu => by simp [h] at hu⟩
    · obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn h hf.continuousOn
      exact ⟨f u, hpos u hu, fun w hw => hmin hw⟩
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  refine ⟨c / J.card, div_pos hc hcard, fun u hu h1 => ?_⟩
  refine Finset.exists_le_of_sum_le hJ ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  exact hcf u ⟨mem_sphere_zero_iff_norm.mpr h1, hu⟩

/-- A difference bound for a function whose derivative is bounded by that of a monotone
majorant outside a countable set. -/
theorem sub_le_of_deriv_le_off_countable {h h' A A' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    {a b : ℝ} (hab : a ≤ b) (hh : ContinuousOn h (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (dA : ∀ u ∈ Ioo a b, HasDerivAt A (A' u) u)
    (dh : ∀ u ∈ Ioo a b, u ∉ S → HasDerivAt h (h' u) u)
    (hle : ∀ u ∈ Ioo a b, u ∉ S → h' u ≤ A' u) : h b - h a ≤ A b - A a := by
  apply le_of_forall_pos_le_add
  intro η hη
  set ε := η / (b - a + 1) with hε
  have hε0 : 0 < ε := div_pos hη (by linarith)
  let c : ℝ → ℝ := fun u => (projIcc a b hab u : ℝ)
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm (u : ℝ) : c u ∈ Icc a b := (projIcc a b hab u).property
  have hcid (u : ℝ) (hu : u ∈ Icc a b) : c u = u := by
    simp only [c, projIcc_of_mem hab hu]
  let f : ℝ → ℝ := fun u => h (c u) - A (c u) - ε * u
  have hf : Continuous f :=
    ((hh.comp_continuous hc hcm).sub (hA.comp_continuous hc hcm)).sub
      (continuous_const.mul continuous_id)
  let f' : ℝ → ℝ := fun u => if u ∈ Ioo a b then h' u - A' u - ε else -ε
  have key : f b ≤ f a := by
    refine le_of_deriv_neg_off_countable (S := S ∪ {a, b}) (f' := f')
      (hS.union (Set.toFinite _).countable) hf (fun u hu => ?_) (fun u hu => ?_) hab
    · have hua : u ≠ a := fun e => hu (Or.inr (Or.inl e))
      have hub : u ≠ b := fun e => hu (Or.inr (Or.inr e))
      have hε' : HasDerivAt (fun t : ℝ => ε * t) ε u := by
        simpa using (hasDerivAt_id u).const_mul ε
      by_cases hin : u ∈ Ioo a b
      · have he : f =ᶠ[𝓝 u] fun t => h t - A t - ε * t := by
          filter_upwards [Ioo_mem_nhds hin.1 hin.2] with t ht
          simp only [f, hcid t (Ioo_subset_Icc_self ht)]
        have h1 := (((dh u hin fun e => hu (Or.inl e)).fun_sub (dA u hin)).fun_sub
          hε').congr_of_eventuallyEq he
        simpa only [f', if_pos hin] using h1
      · have hout : u < a ∨ b < u := by
          rcases lt_trichotomy u a with h1 | h1 | h1
          · exact Or.inl h1
          · exact (hua h1).elim
          · refine Or.inr (lt_of_le_of_ne (le_of_not_gt fun h2 => hin ⟨h1, h2⟩) (Ne.symm hub))
        obtain ⟨k, hk⟩ : ∃ k : ℝ, c =ᶠ[𝓝 u] fun _ => k := by
          rcases hout with h1 | h1
          · refine ⟨a, ?_⟩
            filter_upwards [Iio_mem_nhds h1] with t ht
            simp only [c, projIcc_of_le_left hab (le_of_lt ht)]
          · refine ⟨b, ?_⟩
            filter_upwards [Ioi_mem_nhds h1] with t ht
            simp only [c, projIcc_of_right_le hab (le_of_lt ht)]
        have he : f =ᶠ[𝓝 u] fun t => h k - A k - ε * t := by
          filter_upwards [hk] with t ht
          simp only [f, ht]
        have h1 := (hε'.const_sub (h k - A k)).congr_of_eventuallyEq he
        simpa only [f', if_neg hin] using h1
    · by_cases hin : u ∈ Ioo a b
      · have h1 := hle u hin fun e => hu (Or.inl e)
        simp only [f', if_pos hin]
        linarith
      · simp only [f', if_neg hin]
        linarith
  simp only [f, hcid a (left_mem_Icc.mpr hab), hcid b (right_mem_Icc.mpr hab)] at key
  have h2 : ε * (b - a) ≤ η := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

private theorem abs_sub_le_of_abs_deriv_le {h h' A A' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    {a b : ℝ} (hab : a ≤ b) (hh : ContinuousOn h (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (dA : ∀ u ∈ Ioo a b, HasDerivAt A (A' u) u)
    (dh : ∀ u ∈ Ioo a b, u ∉ S → HasDerivAt h (h' u) u)
    (hle : ∀ u ∈ Ioo a b, u ∉ S → |h' u| ≤ A' u) : |h b - h a| ≤ A b - A a := by
  have h1 := sub_le_of_deriv_le_off_countable hS hab hh hA dA dh
    fun u hu hs => (le_abs_self _).trans (hle u hu hs)
  have h2 := sub_le_of_deriv_le_off_countable (h := fun t => -h t) (h' := fun t => -h' t) hS hab
    hh.neg hA dA (fun u hu hs => (dh u hu hs).neg)
    fun u hu hs => (neg_le_abs _).trans (hle u hu hs)
  rw [abs_le]
  constructor <;> linarith

/-- A ray that meets no face is affine near every time. -/
theorem not_bent_of_off_faces (hΓ : Normalized v Γ) {t : ℝ}
    (ht : space (Γ t) ∈ offFaces v ∅) : ¬ Bent (fun s => space (Γ s)) t := by
  intro hb
  have hc : Continuous fun s => space (Γ s) := continuous_space.comp (continuous_ray hΓ)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ((isOpen_offFaces (v := v) ∅).preimage hc) t ht
  have hW : ∀ s ∈ Icc (t - r / 2) (t + r / 2), space (Γ s) ∈ offFaces v ∅ := by
    intro s hs
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨x, u, h⟩ := affine_space_of_no_faces_between hΓ (by linarith) hW
  refine hb ⟨x, u, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : t - r / 2 < t) (by linarith : t < t + r / 2)]
    with s hs
  exact h s hs

/-- While the projected momentum vanishes and the path stays at zero projected distance, the
ray has no interior bend. -/
private theorem not_bent_of_projection_zero (hΓ : Normalized v Γ) {q : Point} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hW : ∀ s ∈ Icc a b, space (Γ s) ∈ offFaces v J)
    (hz : ∀ s ∈ Icc a b, (gradSpan v J).starProjection (space (Γ s) - q) = 0) :
    ¬ Bent (fun s => space (Γ s)) t := by
  intro hb
  set B := (gradSpan v J)ᗮ.starProjection with hB
  have hmem (s : ℝ) (hs : s ∈ Icc a b) : space (Γ s) - q ∈ (gradSpan v J)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff _).mp (hz s hs)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2).le
  refine hb ⟨space (Γ a) - a • B (momentum Γ a), B (momentum Γ a), ?_⟩
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  have hd : space (Γ s) - space (Γ a) = (s - a) • B (momentum Γ a) := by
    have h1 : space (Γ s) - space (Γ a) ∈ (gradSpan v J)ᗮ := by
      have := Submodule.sub_mem _ (hmem s hs) (hmem a ha)
      rwa [sub_sub_sub_cancel_right] at this
    apply ext_inner_left ℝ
    intro w
    have h2 := (tangential_motion hΓ (Submodule.starProjection_apply_mem (gradSpan v J)ᗮ w)
      hW s hs).2
    have h3 : ⟪B w, space (Γ s) - space (Γ a)⟫ = ⟪w, space (Γ s) - space (Γ a)⟫ := by
      rw [hB, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr h1]
    rw [← h3, real_inner_smul_right, hB, ← Submodule.inner_starProjection_left_eq_right,
      inner_sub_right, h2]
    ring
  rw [eq_add_of_sub_eq hd, sub_smul]
  abel

/-- Bend bound for the rays that meet only the faces of `J`. -/
theorem exists_bend_bound_of_faces (v : Tet) (J : Finset Face)
    (hq : ∃ q : Point, ∀ k ∈ J, bary v k q = 0) :
    ∃ N : ℕ, ∀ Γ : ℝ → Phase v, Normalized v Γ → ∀ a b : ℝ,
      (∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v J) → ∀ S : Finset ℝ,
        (∀ t ∈ S, t ∈ Icc a b ∧ Bent (fun s => space (Γ s)) t) → S.card ≤ N := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · refine ⟨0, fun Γ hΓ a b hW S hS => ?_⟩
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have h := hW t (hS t ht).1
      rw [Finset.coe_empty] at h
      exact not_bent_of_off_faces hΓ h (hS t ht).2
    obtain ⟨q, hq⟩ := hq
    have hsub (k : Face) (hk : k ∈ J) : ∃ N : ℕ, ∀ Γ : ℝ → Phase v, Normalized v Γ → ∀ a b : ℝ,
        (∀ t ∈ Icc a b, space (Γ t) ∈ offFaces v (J.erase k)) → ∀ S : Finset ℝ,
          (∀ t ∈ S, t ∈ Icc a b ∧ Bent (fun s => space (Γ s)) t) → S.card ≤ N :=
      ih _ (Finset.erase_ssubset hk) ⟨q, fun l hl => hq l (Finset.mem_of_mem_erase hl)⟩
    choose Nf hNf using hsub
    set Nmax := ∑ k ∈ J.attach, Nf k.val k.property with hNmax
    obtain ⟨ε, hε, hpair⟩ := exists_grad_pairing_bound v hJ
    set G := ∑ k, ‖grad v k‖ + 1 with hGdef
    have hG : 0 < G := by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (grad v k)
      linarith
    have hgG (k : Face) : ‖grad v k‖ ≤ G := by
      have := Finset.single_le_sum (fun k _ => norm_nonneg (grad v k)) (Finset.mem_univ k)
      linarith
    set η := ε / (2 * G) with hηdef
    have hη : 0 < η := div_pos hε (by linarith)
    set M := Nat.floor (Real.pi / η) + 1 with hM
    refine ⟨2 + Nmax * (M * 2), fun Γ hΓ a b hW S hS => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hab : a ≤ b := by
      obtain ⟨t, ht⟩ := hne
      exact (hS t ht).1.1.trans (hS t ht).1.2
    obtain ⟨m, n, hmot⟩ := radial_motion hΓ hq hW
    set P := (gradSpan v J).starProjection with hP
    set ρ : ℝ → ℝ := fun t => ‖P (space (Γ t) - q)‖ ^ 2 with hρ
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hn : n = ‖P (momentum Γ a)‖ ^ 2 := ((hmot a ha).1).symm
    have hn0 : 0 ≤ n := hn ▸ sq_nonneg _
    set r := ρ a with hr
    set K := r * n - m ^ 2 with hK
    have hρt (t : ℝ) (ht : t ∈ Icc a b) : ρ t = r + 2 * m * (t - a) + n * (t - a) ^ 2 :=
      (hmot t ht).2.2
    have hident (t : ℝ) (ht : t ∈ Icc a b) : n * ρ t = K + (m + n * (t - a)) ^ 2 := by
      rw [hρt t ht, hK]
      ring
    have hK0 : 0 ≤ K := by
      have h1 := abs_real_inner_le_norm (P (space (Γ a) - q)) (P (momentum Γ a))
      have h2 := (hmot a ha).2.1
      rw [sub_self, mul_zero, add_zero] at h2
      rw [h2] at h1
      have h3 := pow_le_pow_left₀ (abs_nonneg m) h1 2
      rw [sq_abs, mul_pow, ← hn] at h3
      exact sub_nonneg.mpr h3
    set Z := S.filter fun t => ρ t = 0 with hZ
    set R := S.filter fun t => ¬ ρ t = 0 with hR
    have hcard : S.card = Z.card + R.card := (Finset.card_filter_add_card_filter_not _).symm
    have hZ2 : Z.card ≤ 2 := by
      by_cases hn1 : n = 0
      · have hsubZ : Z ⊆ {a, b} := by
          intro t ht
          obtain ⟨htS, ht0⟩ := Finset.mem_filter.mp ht
          have htm := (hS t htS).1
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push Not at h
          have hin : t ∈ Ioo a b :=
            ⟨lt_of_le_of_ne htm.1 h.1.symm, lt_of_le_of_ne htm.2 h.2⟩
          have hm : m = 0 := by
            have h1 : K = -m ^ 2 := by rw [hK, hn1]; ring
            have h2 : m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
            exact pow_eq_zero_iff two_ne_zero |>.mp h2
          have hr0 : r = 0 := by
            have h1 := hρt t htm
            rw [ht0, hm, hn1] at h1
            linarith
          refine not_bent_of_projection_zero (J := J) (q := q) hΓ hin hW (fun s hs => ?_)
            (hS t htS).2
          have h1 := hρt s hs
          rw [hr0, hm, hn1] at h1
          have h2 : ρ s = 0 := by rw [h1]; ring
          exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
        exact (Finset.card_le_card hsubZ).trans Finset.card_le_two
      · have h1 : Z.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro s hs t ht
          have key (u : ℝ) (hu : u ∈ Z) : m + n * (u - a) = 0 := by
            obtain ⟨huS, hu0⟩ := Finset.mem_filter.mp hu
            have h2 := hident u (hS u huS).1
            rw [hu0, mul_zero] at h2
            have h3 : (m + n * (u - a)) ^ 2 = 0 :=
              le_antisymm (by linarith) (sq_nonneg _)
            exact pow_eq_zero_iff two_ne_zero |>.mp h3
          have h2 : n * (s - t) = 0 := by linear_combination key s hs - key t ht
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn1)
        omega
    set A : ℝ → ℝ := fun t => Real.arctan ((m + n * (t - a)) / √K) with hAdef
    have hAmono : Monotone A := fun s t hst => by
      apply Real.arctan_strictMono.monotone
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      nlinarith
    let key : ℝ → ℕ × Bool := fun t =>
      (Nat.floor ((A t + Real.pi / 2) / η), decide (0 ≤ m + n * (t - a)))
    have hApos (t : ℝ) : 0 ≤ (A t + Real.pi / 2) / η :=
      div_nonneg (by linarith [Real.neg_pi_div_two_lt_arctan ((m + n * (t - a)) / √K)]) hη.le
    have hmaps : ∀ t ∈ R, key t ∈ Finset.range M ×ˢ (Finset.univ : Finset Bool) := by
      intro t _
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      have h1 : (A t + Real.pi / 2) / η ≤ Real.pi / η :=
        div_le_div_of_nonneg_right
          (by linarith [Real.arctan_lt_pi_div_two ((m + n * (t - a)) / √K)]) hη.le
      exact Nat.lt_succ_of_le (Nat.floor_le_floor h1)
    have hfiber : ∀ κ ∈ Finset.range M ×ˢ (Finset.univ : Finset Bool),
        (R.filter fun t => key t = κ).card ≤ Nmax := by
      intro κ _
      set F := R.filter fun t => key t = κ with hF
      rcases F.eq_empty_or_nonempty with h | hFne
      · rw [h]
        exact Nat.zero_le _
      set t1 := F.min' hFne with ht1
      set t2 := F.max' hFne with ht2
      have hmemF (t : ℝ) (ht : t ∈ F) : t ∈ S ∧ ρ t ≠ 0 ∧ key t = κ := by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        exact ⟨h3, h4, h2⟩
      have h1F := hmemF t1 (F.min'_mem hFne)
      have h2F := hmemF t2 (F.max'_mem hFne)
      have ht12 : t1 ≤ t2 := F.min'_le _ (F.max'_mem hFne)
      have h1m := (hS t1 h1F.1).1
      have h2m := (hS t2 h2F.1).1
      have hIcc : Icc t1 t2 ⊆ Icc a b := Icc_subset_Icc h1m.1 h2m.2
      have hρ0 (t : ℝ) : 0 ≤ ρ t := sq_nonneg _
      have hρpos : ∀ t ∈ Icc t1 t2, 0 < ρ t := by
        intro t ht
        have htm := hIcc ht
        by_cases hn1 : n = 0
        · have hm : m = 0 := by
            have h1 : K = -m ^ 2 := by rw [hK, hn1]; ring
            have h2 : m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
            exact pow_eq_zero_iff two_ne_zero |>.mp h2
          have e : ρ t = ρ t1 := by rw [hρt t htm, hρt t1 h1m, hm, hn1]; ring
          rw [e]
          exact lt_of_le_of_ne (hρ0 _) h1F.2.1.symm
        have hnp : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hn1)
        have hpos1 : 0 < K + (m + n * (t1 - a)) ^ 2 := by
          rw [← hident t1 h1m]
          exact mul_pos hnp (lt_of_le_of_ne (hρ0 _) h1F.2.1.symm)
        have hsame : (0 ≤ m + n * (t1 - a)) ↔ (0 ≤ m + n * (t2 - a)) := by
          have h := congrArg Prod.snd (h1F.2.2.trans h2F.2.2.symm)
          exact decide_eq_decide.mp h
        have hsq : (m + n * (t1 - a)) ^ 2 = 0 ∨ 0 < (m + n * (t1 - a)) ^ 2 :=
          (sq_nonneg _).eq_or_lt.imp Eq.symm id
        have hpos : 0 < K + (m + n * (t - a)) ^ 2 := by
          rcases eq_or_lt_of_le hK0 with hKz | hKp
          · have hne1 : m + n * (t1 - a) ≠ 0 := by
              intro h
              rw [h, ← hKz] at hpos1
              norm_num at hpos1
            have hne : m + n * (t - a) ≠ 0 := by
              rcases lt_or_gt_of_ne hne1 with h | h
              · have h2 : ¬ 0 ≤ m + n * (t2 - a) := fun h' => not_le.mpr h (hsame.mpr h')
                have h3 : m + n * (t - a) ≤ m + n * (t2 - a) := by nlinarith [ht.2]
                exact (lt_of_le_of_lt h3 (not_le.mp h2)).ne
              · have h3 : m + n * (t1 - a) ≤ m + n * (t - a) := by nlinarith [ht.1]
                exact (lt_of_lt_of_le h h3).ne'
            have := sq_pos_of_ne_zero hne
            linarith
          · linarith [sq_nonneg (m + n * (t - a))]
        rw [← hident t htm] at hpos
        exact pos_of_mul_pos_right hpos hn0
      have hAclose : ∀ t ∈ Icc t1 t2, |A t - A t1| < η := by
        intro t ht
        have h0 : A t1 ≤ A t := hAmono ht.1
        have h2 : A t ≤ A t2 := hAmono ht.2
        have hfl : Nat.floor ((A t1 + Real.pi / 2) / η) = Nat.floor ((A t2 + Real.pi / 2) / η) :=
          congrArg Prod.fst (h1F.2.2.trans h2F.2.2.symm)
        have h3 := Nat.lt_floor_add_one ((A t2 + Real.pi / 2) / η)
        have h4 := Nat.floor_le (hApos t1)
        rw [← hfl] at h3
        have h5 : (A t2 + Real.pi / 2) / η - (A t1 + Real.pi / 2) / η < 1 := by linarith
        rw [div_sub_div_same, div_lt_one hη] at h5
        rw [abs_of_nonneg (sub_nonneg.mpr h0)]
        linarith
      have hunit : P (space (Γ t1) - q) ≠ 0 := by
        intro h
        apply h1F.2.1
        simp only [hρ, h, norm_zero]
        norm_num
      obtain ⟨k, hk, hkε⟩ := hpair (‖P (space (Γ t1) - q)‖⁻¹ • P (space (Γ t1) - q))
        (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
        (norm_smul_inv_norm hunit)
      have hsqrt (t : ℝ) : √(ρ t) = ‖P (space (Γ t) - q)‖ := Real.sqrt_sq (norm_nonneg _)
      set h : ℝ → ℝ := fun t => bary v k (space (Γ t)) / √(ρ t) with hhdef
      have hcont : Continuous fun t => space (Γ t) := continuous_space.comp (continuous_ray hΓ)
      have hk1 : ε ≤ h t1 := by
        have h1 : h t1 = ⟪grad v k, ‖P (space (Γ t1) - q)‖⁻¹ • P (space (Γ t1) - q)⟫ := by
          rw [real_inner_smul_right, hP, inner_grad_displacement hk (hq k hk), hhdef]
          simp only [hsqrt, div_eq_inv_mul, hP]
        have h2 : 0 ≤ h t1 := by
          refine div_nonneg ?_ (Real.sqrt_nonneg _)
          have h3 : Inside v (space (Γ t1)) := by
            rw [← lift_space]
            exact (lift (Γ t1)).property.1
          exact h3 k
        rw [← h1, abs_of_nonneg h2] at hkε
        exact hkε
      have hnear : ∀ t ∈ Icc t1 t2, 0 < bary v k (space (Γ t)) := by
        intro t ht
        have hst : Icc t1 t ⊆ Icc t1 t2 := Icc_subset_Icc_right ht.2
        have hsq (u : ℝ) (hu : u ∈ Icc t1 t) : 0 < √(ρ u) := Real.sqrt_pos.mpr (hρpos u (hst hu))
        set A' : ℝ → ℝ := fun u => √K / ρ u with hA'
        have dA (u : ℝ) (hu : u ∈ Ioo t1 t) : HasDerivAt (fun s => G * A s) (G * A' u) u := by
          apply HasDerivAt.const_mul
          have h1 : HasDerivAt (fun s => (m + n * (s - a)) / √K) (n / √K) u := by
            have := ((((hasDerivAt_id u).sub_const a).const_mul n).const_add m).div_const (√K)
            simpa using this
          refine h1.arctan.congr_deriv ?_
          simp only [hA']
          rcases eq_or_lt_of_le hK0 with hKz | hKp
          · rw [← hKz]
            simp
          have hsK : 0 < √K := Real.sqrt_pos.mpr hKp
          have hρu := hρpos u (hst (Ioo_subset_Icc_self hu))
          have hid := hident u (hIcc (hst (Ioo_subset_Icc_self hu)))
          have hnp : 0 < n := by
            refine lt_of_le_of_ne hn0 fun h0 => ?_
            rw [← h0, zero_mul] at hid
            linarith [sq_nonneg (m + 0 * (u - a))]
          have hsKsq : √K ^ 2 = K := Real.sq_sqrt hK0
          have e : 1 + ((m + n * (u - a)) / √K) ^ 2 = n * ρ u / √K ^ 2 := by
            rw [hid, div_pow, hsKsq]
            field_simp
          rw [e]
          field_simp
        set d : ℝ → ℝ := fun u => ⟪grad v k, momentum Γ u⟫ / √(ρ u) -
          bary v k (space (Γ u)) *
            ⟪P (space (Γ u) - q), P (momentum Γ u)⟫ / √(ρ u) ^ 3 with hddef
        have dh (u : ℝ) (hu : u ∈ Ioo t1 t) (hs : u ∉ {s | Hyperbolic (Γ s)}) :
            HasDerivAt h (d u) u := by
          have hum := hIcc (hst (Ioo_subset_Icc_self hu))
          have hg := (glancing_or_hyperbolic (Γ u)).resolve_right hs
          have o : LocalObservable v univ fun z => bary v k z.1.1 :=
            { smooth := fun _ _ _ _ => by
                have : ContDiff ℝ ∞ fun z : Ambient => bary v k z.1.1 := by
                  unfold bary
                  exact contDiff_const.add (contDiff_const.inner ℝ
                    ((contDiff_fst.comp contDiff_fst).sub contDiff_const))
                exact this.contDiffAt
              invariant := fun z z' _ _ _ _ h => by rw [h.1] }
          have db := o.hasDerivAt_of_glancing isOpen_univ hΓ (mem_univ (space (Γ u))) hg
          have dbe : fderiv ℝ (fun z : Ambient => bary v k z.1.1) (lift (Γ u)).val
              (flow (lift (Γ u)).val) = ⟪grad v k, momentum Γ u⟫ := by
            set z := (lift (Γ u)).val with hz
            have h1 : HasDerivAt (fun r : ℝ => bary v k (z + r • flow z).1.1)
                ⟪grad v k, z.2.1⟫ 0 := by
              have e : (fun r : ℝ => bary v k (z + r • flow z).1.1) =
                  fun r => bary v k z.1.1 + r * ⟪grad v k, z.2.1⟫ := by
                funext r
                change bary v k (z.1.1 + r • z.2.1) = _
                unfold bary
                rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, add_assoc]
              rw [e]
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪grad v k, z.2.1⟫).const_add
                (bary v k z.1.1)
            have h2 : HasDerivAt (fun r : ℝ => z + r • flow z) (flow z) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flow z)).const_add z
            have h3 : HasFDerivAt (fun z : Ambient => bary v k z.1.1)
                (fderiv ℝ (fun z : Ambient => bary v k z.1.1) z) (z + (0 : ℝ) • flow z) := by
              rw [zero_smul, add_zero]
              refine ((o.smooth z ?_ (mem_univ _) (punctured_shell _)).differentiableAt
                (by simp)).hasFDerivAt
              exact (lift (Γ u)).property.1
            have h4 := h3.comp_hasDerivAt 0 h2
            exact h4.unique h1
          rw [dbe] at db
          have eb : along (fun z => bary v k z.1.1) Γ = fun s => bary v k (space (Γ s)) := by
            funext s
            rw [along, lift_space]
          rw [eb] at db
          have dρ : HasDerivAt (fun s => r + 2 * m * (s - a) + n * (s - a) ^ 2)
              (2 * (m + n * (u - a))) u := by
            have h1 := (hasDerivAt_id u).sub_const a
            exact (((h1.const_mul (2 * m)).const_add r).fun_add
              ((h1.fun_pow 2).const_mul n)).congr_deriv (by simp; ring)
          have hρu : 0 < r + 2 * m * (u - a) + n * (u - a) ^ 2 := by
            rw [← hρt u hum]
            exact hρpos u (hst (Ioo_subset_Icc_self hu))
          have dq := db.fun_div (dρ.sqrt hρu.ne') (Real.sqrt_pos.mpr hρu).ne'
          have hin : u ∈ Ioo a b :=
            ⟨h1m.1.trans_lt hu.1, hu.2.trans_le (ht.2.trans h2m.2)⟩
          have e : h =ᶠ[𝓝 u] fun s => bary v k (space (Γ s)) /
              √(r + 2 * m * (s - a) + n * (s - a) ^ 2) := by
            filter_upwards [Ioo_mem_nhds hin.1 hin.2] with s hs
            simp only [hhdef, hρt s (Ioo_subset_Icc_self hs)]
          refine (dq.congr_of_eventuallyEq e).congr_deriv ?_
          have hs2 : √(r + 2 * m * (u - a) + n * (u - a) ^ 2) = √(ρ u) := by rw [hρt u hum]
          have hpos : 0 < √(ρ u) := hsq u (Ioo_subset_Icc_self hu)
          simp only [hddef, hs2, (hmot u hum).2.1]
          field_simp
        have hbound (u : ℝ) (hu : u ∈ Ioo t1 t) : |d u| ≤ G * A' u := by
          have hum := hIcc (hst (Ioo_subset_Icc_self hu))
          have hρu := hρpos u (hst (Ioo_subset_Icc_self hu))
          have hs := hsq u (Ioo_subset_Icc_self hu)
          have hs2 : √(ρ u) ^ 2 = ρ u := Real.sq_sqrt hρu.le
          set X := P (space (Γ u) - q) with hX
          set Y := P (momentum Γ u) with hY
          set Φ := ⟪X, Y⟫ with hΦ
          have hXn : ‖X‖ ^ 2 = ρ u := rfl
          have hYn : ‖Y‖ ^ 2 = n := (hmot u hum).1
          have hΦv : Φ = m + n * (u - a) := (hmot u hum).2.1
          set e := Y - (Φ / ρ u) • X with he
          have hen : ‖e‖ ^ 2 = K / ρ u := by
            have h1 : ‖e‖ ^ 2 = n - Φ ^ 2 / ρ u := by
              rw [he, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hΦ, norm_smul,
                mul_pow, Real.norm_eq_abs, sq_abs, hXn, hYn]
              field_simp
              ring
            have h2 := hident u hum
            rw [← hΦv] at h2
            rw [h1]
            field_simp
            linear_combination h2
          have hde : d u = ⟪grad v k, e⟫ / √(ρ u) := by
            have h1 : ⟪grad v k, X⟫ = bary v k (space (Γ u)) :=
              inner_grad_displacement hk (hq k hk) _
            have h2 : ⟪grad v k, Y⟫ = ⟪grad v k, momentum Γ u⟫ := inner_grad_starProjection hk _
            rw [he, inner_sub_right, real_inner_smul_right, h1, h2]
            have h3 : √(ρ u) ^ 3 = √(ρ u) * ρ u := by rw [pow_succ', hs2]
            simp only [hddef, ← hX, ← hY, ← hΦ, h3]
            field_simp
          have hee : ‖e‖ = √K / √(ρ u) := by
            rw [← Real.sqrt_sq (norm_nonneg e), hen, Real.sqrt_div hK0]
          rw [hde, abs_div, abs_of_pos hs, div_le_iff₀ hs]
          have h1 := abs_real_inner_le_norm (grad v k) e
          have h2 : ‖grad v k‖ * ‖e‖ ≤ G * ‖e‖ :=
            mul_le_mul_of_nonneg_right (hgG k) (norm_nonneg _)
          have h3 : G * A' u * √(ρ u) = G * ‖e‖ := by
            rw [hee]
            simp only [hA']
            field_simp
            rw [hs2]
          rw [h3]
          exact h1.trans h2
        have hcontA : Continuous fun s => G * A s := by
          simp only [hAdef]
          fun_prop
        have hconth : ContinuousOn h (Icc t1 t) := by
          refine ContinuousOn.div ?_ ?_ fun u hu => (hsq u hu).ne'
          · exact ((continuous_bary k).comp hcont).continuousOn
          · exact ((P.continuous.comp (hcont.sub continuous_const)).norm.pow 2).sqrt.continuousOn
        have hdiff := abs_sub_le_of_abs_deriv_le (countable_hyperbolic hΓ) ht.1 hconth
          hcontA.continuousOn dA (fun u hu hs => dh u hu hs) (fun u hu _ => hbound u hu)
        have h1 := hAclose t ht
        have h2 : G * A t - G * A t1 < G * η := by
          rw [← mul_sub]
          exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt h1) hG
        have h3 : G * η = ε / 2 := by
          rw [hηdef]
          field_simp
        have h4 := (abs_le.mp hdiff).1
        have h5 : 0 < h t := by linarith
        exact (div_pos_iff_of_pos_right (hsq t (right_mem_Icc.mpr ht.1))).mp h5
      have hW' : ∀ t ∈ Icc t1 t2, space (Γ t) ∈ offFaces v (J.erase k) := by
        intro t ht l hl
        by_cases hlk : l = k
        · rw [hlk]
          exact hnear t ht
        · exact hW t (hIcc ht) l fun h => hl (Finset.mem_erase.mpr ⟨hlk, h⟩)
      refine (hNf k hk Γ hΓ t1 t2 hW' F fun t ht => ?_).trans ?_
      · exact ⟨⟨F.min'_le _ ht, F.le_max' _ ht⟩, (hS t (hmemF t ht).1).2⟩
      · exact Finset.single_le_sum (f := fun k : J => Nf k.val k.property)
          (fun _ _ => Nat.zero_le _) (Finset.mem_attach J ⟨k, hk⟩)
    have hR2 := Finset.card_le_mul_card_image_of_maps_to hmaps Nmax hfiber
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at hR2
    omega

end HearingTetrahedra.Wave.PeriodicTrace
