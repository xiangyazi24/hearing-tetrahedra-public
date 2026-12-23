import HearingTetrahedra.LowContactGerm.Expansion
import Mathlib.Data.Prod.Lex

/-!
# Uniqueness of the leading template in a positive mixture

A template is a triple `(B, D, ν)`; its profile is the mean of `U_ν (D t + B)`
and `U_ν (D t - B)`. A constant minus a positive combination of finitely many
profiles determines, from its germ at the origin, the template which has the
largest `D`, then the largest `B`, then the smallest `ν`. The reason is that
the profile has the branch point `(B + i) / D`, where it contains the power
`x ^ ν` with a negative coefficient, while profiles with smaller `D` are
analytic there. No cancellation is possible since all coefficients have one sign.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open Filter Set LowContact
open scoped Topology Real

/-- The offset, scale and reciprocal opening of a wall profile. -/
@[ext]
structure Template where
  /-- The offset `B`. -/
  offset : ℝ
  /-- The scale `D`. -/
  scale : ℝ
  /-- The reciprocal opening `ν`. -/
  nu : ℝ

/-- The strict inequalities satisfied by the wall profiles of a tetrahedron. -/
structure Template.Admissible (T : Template) : Prop where
  one_lt : 1 < T.nu
  lt_two : T.nu < 2
  offset_nonneg : 0 ≤ T.offset
  scale_pos : 0 < T.scale
  offset_lt : T.offset < wedgePole T.nu

/-- The symmetric profile of a template. -/
def Template.profile (T : Template) (t : ℂ) : ℂ :=
  (complexKernel T.nu (T.scale * t + T.offset) + complexKernel T.nu (T.scale * t - T.offset)) / 2

namespace Template

variable {S T : Template}

/-- The branch point of a template in the upper half plane. -/
def branch (T : Template) : ℂ := (T.offset / T.scale : ℝ) + ((T.scale⁻¹ : ℝ) : ℂ) * Complex.I

/-- One of the two halves of a profile at the branch point of a template with a scale at
least as large. -/
private theorem expansion_half (hS : S.Admissible) (hT : T.Admissible) (hD : S.scale ≤ T.scale)
    (hν : S.scale = T.scale → S.offset = T.offset → T.nu ≤ S.nu) {b : ℝ}
    (hb : b = S.offset ∨ b = -S.offset) :
    ∃ c : ℝ, Expansion (fun z => complexKernel S.nu (S.scale * z + b)) T.branch T.nu c ∧
      c ≤ 0 ∧ (S = T → b = -S.offset → c < 0) ∧ (S ≠ T → c = 0) := by
  have hTs := hT.scale_pos
  have hSs := hS.scale_pos
  have hν0 : 0 < S.nu := by linarith [hS.one_lt]
  have hval : (S.scale : ℂ) * T.branch + b =
      ((S.scale * (T.offset / T.scale) + b : ℝ) : ℂ) + ((S.scale / T.scale : ℝ) : ℂ) * Complex.I := by
    unfold branch
    push_cast
    ring
  have him : ((S.scale : ℂ) * T.branch + b).im = S.scale / T.scale := by
    rw [hval]
    simp
  have hre : ((S.scale : ℂ) * T.branch + b).re = S.scale * (T.offset / T.scale) + b := by
    rw [hval]
    simp
  by_cases hI : (S.scale : ℂ) * T.branch + b = Complex.I
  · rw [hI] at him hre
    simp only [Complex.I_im, Complex.I_re] at him hre
    have h1 : S.scale = T.scale := by
      rw [eq_div_iff hTs.ne', one_mul] at him
      exact him.symm
    have h2 : T.offset + b = 0 := by
      rw [h1, mul_div_cancel₀ _ hTs.ne'] at hre
      exact hre.symm
    have h3 : S.offset = T.offset := by
      have := hS.offset_nonneg
      have := hT.offset_nonneg
      rcases hb with h | h <;> linarith
    refine ⟨_, expansion_branch (D := S.scale) hν0 hSs (hν h1 h3) fun x => ?_, ?_, ?_, ?_⟩
    · rw [mul_sub, sub_add_eq_add_sub, hI]
      push_cast
      ring
    · split_ifs
      · have := sine_neg hS.one_lt hS.lt_two
        have h4 : 0 < (S.scale / 2) ^ S.nu := Real.rpow_pos_of_pos (by linarith) _
        nlinarith [mul_neg_of_pos_of_neg hν0 this]
      · exact le_rfl
    · intro h _
      rw [if_pos (by rw [h])]
      have := sine_neg hS.one_lt hS.lt_two
      have h4 : 0 < (S.scale / 2) ^ S.nu := Real.rpow_pos_of_pos (by linarith) _
      nlinarith [mul_neg_of_pos_of_neg hν0 this]
    · intro h
      rw [if_neg]
      intro h4
      exact h (Template.ext h3 h1 h4.symm)
  · have ha := complexKernel_analyticAt_upper hν0 (y := (S.scale : ℂ) * T.branch + b)
      (by rw [him]; positivity) (by rw [him]; exact (div_le_one hTs).mpr hD) hI
    have hl : AnalyticAt ℂ (fun z : ℂ => (S.scale : ℂ) * z + b) T.branch :=
      (analyticAt_const.mul analyticAt_id).add analyticAt_const
    refine ⟨0, ?_, le_rfl, ?_, fun _ => rfl⟩
    · rw [Complex.ofReal_zero]
      exact expansion_analytic hT.lt_two (AnalyticAt.comp (g := complexKernel S.nu) ha hl)
    · intro h h'
      exfalso
      apply hI
      rw [hval, h', h, mul_div_cancel₀ _ hTs.ne', div_self hTs.ne']
      simp

/-- The profile at the branch point of a template which comes first. -/
private theorem expansion_profile (hS : S.Admissible) (hT : T.Admissible) (hD : S.scale ≤ T.scale)
    (hν : S.scale = T.scale → S.offset = T.offset → T.nu ≤ S.nu) :
    ∃ c : ℝ, Expansion S.profile T.branch T.nu c ∧
      c ≤ 0 ∧ (S = T → c < 0) ∧ (S ≠ T → c = 0) := by
  obtain ⟨a, ha, a1, -, a3⟩ := expansion_half hS hT hD hν (Or.inl rfl)
  obtain ⟨b, hb, b1, b2, b3⟩ := expansion_half hS hT hD hν (Or.inr rfl)
  refine ⟨2⁻¹ * (a + b), ?_, by linarith, fun h => ?_, fun h => ?_⟩
  · have := (ha.add hb).const_mul 2⁻¹
    push_cast at this ⊢
    convert this using 2 with z
    unfold profile
    rw [div_eq_inv_mul, ← sub_eq_add_neg]
  · linarith [b2 h rfl]
  · rw [a3 h, b3 h]
    ring

/-- A profile is analytic near the origin. -/
theorem profile_analyticAt_zero (hT : T.Admissible) : AnalyticAt ℂ T.profile 0 := by
  have hb : |T.offset| < wedgePole T.nu := by
    rw [abs_of_nonneg hT.offset_nonneg]
    exact hT.offset_lt
  have h1 := complexKernel_analyticAt_real hT.one_lt hT.lt_two hb
  have h2 := complexKernel_analyticAt_real (y := -T.offset) hT.one_lt hT.lt_two (by rwa [abs_neg])
  have l1 : AnalyticAt ℂ (fun t : ℂ => (T.scale : ℂ) * t + T.offset) 0 :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have l2 : AnalyticAt ℂ (fun t : ℂ => (T.scale : ℂ) * t - T.offset) 0 :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact ((AnalyticAt.comp (g := complexKernel T.nu) (by simpa using h1) l1).add
    (AnalyticAt.comp (g := complexKernel T.nu) (by simpa using h2) l2)).div_const

/-- A profile is analytic in the half strip below the branch point of a template with a
scale at least as large. -/
private theorem profile_analyticAt_strip (hS : S.Admissible) (hT : T.Admissible)
    (hD : S.scale ≤ T.scale) {z : ℂ} (h0 : 0 < z.im) (h1 : z.im < T.scale⁻¹) :
    AnalyticAt ℂ S.profile z := by
  have hν0 : 0 < S.nu := by linarith [hS.one_lt]
  have hlt : S.scale * z.im < 1 := by
    calc
      _ ≤ T.scale * z.im := mul_le_mul_of_nonneg_right hD h0.le
      _ < T.scale * T.scale⁻¹ := mul_lt_mul_of_pos_left h1 hT.scale_pos
      _ = 1 := mul_inv_cancel₀ hT.scale_pos.ne'
  have hpos := mul_pos hS.scale_pos h0
  have key (y : ℂ) (hy : y.im = S.scale * z.im) : AnalyticAt ℂ (complexKernel S.nu) y := by
    refine complexKernel_analyticAt_upper hν0 (by rwa [hy]) (by rw [hy]; exact hlt.le) ?_
    rintro rfl
    rw [Complex.I_im] at hy
    linarith
  have l1 : AnalyticAt ℂ (fun t : ℂ => (S.scale : ℂ) * t + S.offset) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have l2 : AnalyticAt ℂ (fun t : ℂ => (S.scale : ℂ) * t - S.offset) z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact ((AnalyticAt.comp (g := complexKernel S.nu) (key _ (by simp)) l1).add
    (AnalyticAt.comp (g := complexKernel S.nu) (key _ (by simp)) l2)).div_const

end Template

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equal germs at the origin remain equal below the branch point of a template with the
largest scale. -/
private theorem equal_below_branch {m : ι → ℝ} {n : κ → ℝ} {S : ι → Template} {S' : κ → Template}
    {C C' : ℂ} (hS : ∀ i, (S i).Admissible) (hS' : ∀ i, (S' i).Admissible)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), C - ∑ i, m i * (S i).profile t = C' - ∑ i, n i * (S' i).profile t)
    {T : Template} (hT : T.Admissible) (hD : ∀ i, (S i).scale ≤ T.scale)
    (hD' : ∀ i, (S' i).scale ≤ T.scale) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, C - ∑ i, m i * (S i).profile (T.branch - x * Complex.I) =
      C' - ∑ i, n i * (S' i).profile (T.branch - x * Complex.I) := by
  let U : Set ℂ := {z | 0 < z.im ∧ z.im < T.scale⁻¹}
  have hinv : 0 < T.scale⁻¹ := inv_pos.mpr hT.scale_pos
  have hU : Convex ℝ U :=
    (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt T.scale⁻¹)
  have a1 : AnalyticOnNhd ℂ (fun t => C - ∑ i, m i * (S i).profile t) U := fun z hz =>
    analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((S i).profile_analyticAt_strip (hS i) hT (hD i) hz.1 hz.2))
  have a2 : AnalyticOnNhd ℂ (fun t => C' - ∑ i, n i * (S' i).profile t) U := fun z hz =>
    analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((S' i).profile_analyticAt_strip (hS' i) hT (hD' i) hz.1 hz.2))
  have hline : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ => (x : ℂ) * Complex.I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < T.scale⁻¹ := nhdsWithin_le_nhds (gt_mem_nhds hinv)
  obtain ⟨x, hx1, hx2, hx3⟩ := (hline.eventually h.eventually_nhds |>.and
    (hlt.and self_mem_nhdsWithin)).exists
  have hx3' : 0 < x := hx3
  have hxU : (x : ℂ) * Complex.I ∈ U := by
    constructor <;> simp [hx3', hx2]
  have heq := a1.eqOn_of_preconnected_of_eventuallyEq a2 hU.isPreconnected hxU hx1
  filter_upwards [hlt, self_mem_nhdsWithin] with y h1 h2
  have h2' : 0 < y := h2
  apply heq
  have him : (T.branch - y * Complex.I).im = T.scale⁻¹ - y := by
    unfold Template.branch
    simp
  constructor
  · rw [him]
    linarith
  · rw [him]
    linarith

/-- A template of the first mixture which precedes all others occurs in the second mixture. -/
theorem template_occurs {m : ι → ℝ} {n : κ → ℝ} {S : ι → Template} {S' : κ → Template}
    {C C' : ℂ} (hm : ∀ i, 0 < m i) (hS : ∀ i, (S i).Admissible) (hS' : ∀ i, (S' i).Admissible)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), C - ∑ i, m i * (S i).profile t = C' - ∑ i, n i * (S' i).profile t)
    (i₀ : ι) (hD : ∀ i, (S i).scale ≤ (S i₀).scale) (hD' : ∀ i, (S' i).scale ≤ (S i₀).scale)
    (hν : ∀ i, (S i).scale = (S i₀).scale → (S i).offset = (S i₀).offset → (S i₀).nu ≤ (S i).nu)
    (hν' : ∀ i, (S' i).scale = (S i₀).scale → (S' i).offset = (S i₀).offset →
      (S i₀).nu ≤ (S' i).nu) : ∃ j, S' j = S i₀ := by
  classical
  by_contra hno
  push Not at hno
  choose c hc c1 c2 _ using fun i => (S i).expansion_profile (hS i) (hS i₀) (hD i) (hν i)
  choose c' hc' _ _ c3' using fun i => (S' i).expansion_profile (hS' i) (hS i₀) (hD' i) (hν' i)
  have e1 := expansion_sum Finset.univ fun i _ => (hc i).const_mul (m i)
  have e2 := expansion_sum Finset.univ fun i _ => (hc' i).const_mul (n i)
  have e3 := e1.add (e2.const_mul (-1))
  have hz : (∑ i, (m i : ℂ) * c i) + -1 * ∑ i, (n i : ℂ) * c' i = 0 := by
    refine e3.eq_zero (hS i₀).one_lt (k := C - C') ?_
    filter_upwards [equal_below_branch hS hS' h (hS i₀) hD hD'] with x hx
    linear_combination -hx
  have hz' : ∑ i, (n i : ℂ) * c' i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [c3' i (hno i), Complex.ofReal_zero, mul_zero]
  rw [hz', mul_zero, add_zero] at hz
  have hz'' : ∑ i, m i * c i = 0 := by exact_mod_cast hz
  have hneg : ∑ i, m i * c i < 0 := by
    apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hm i).le (c1 i))
    exact ⟨i₀, Finset.mem_univ _, mul_neg_of_pos_of_neg (hm i₀) (c2 i₀ rfl)⟩
  linarith

/-- The order of the templates: large scale first, then large offset, then small `ν`. -/
def Template.rank (T : Template) : ℝ ×ₗ ℝ ×ₗ ℝ := toLex (-T.scale, toLex (-T.offset, T.nu))

private theorem Template.rank_le {S T : Template} (h : T.rank ≤ S.rank) :
    S.scale ≤ T.scale ∧ (S.scale = T.scale → S.offset = T.offset → T.nu ≤ S.nu) := by
  unfold Template.rank at h
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
  dsimp only at h
  constructor
  · rcases h with h | ⟨h, -⟩ <;> linarith
  · intro h1 h2
    rcases h with h | ⟨-, h | ⟨-, h⟩⟩
    · linarith
    · linarith
    · exact h

private theorem Template.rank_injective : Function.Injective Template.rank := by
  intro S T h
  have h1 := Prod.mk.inj (toLex_inj.mp h)
  have h2 := Prod.mk.inj (toLex_inj.mp h1.2)
  exact Template.ext (neg_inj.mp h2.1) (neg_inj.mp h1.1) h2.2

/-- **The first template of a positive mixture is determined by the germ at the origin.** -/
theorem first_template_unique {m : ι → ℝ} {n : κ → ℝ} {S : ι → Template} {S' : κ → Template}
    {C C' : ℂ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hS : ∀ i, (S i).Admissible)
    (hS' : ∀ i, (S' i).Admissible)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), C - ∑ i, m i * (S i).profile t = C' - ∑ i, n i * (S' i).profile t)
    {i₀ : ι} {j₀ : κ} (hi : ∀ i, (S i₀).rank ≤ (S i).rank) (hj : ∀ j, (S' j₀).rank ≤ (S' j).rank) :
    S i₀ = S' j₀ := by
  apply Template.rank_injective
  rcases le_total (S i₀).rank (S' j₀).rank with hle | hle
  · obtain ⟨j, hj'⟩ := template_occurs hm hS hS' h i₀ (fun i => (Template.rank_le (hi i)).1)
      (fun j => (Template.rank_le (hle.trans (hj j))).1)
      (fun i => (Template.rank_le (hi i)).2) (fun j => (Template.rank_le (hle.trans (hj j))).2)
    exact le_antisymm hle (hj' ▸ hj j)
  · obtain ⟨i, hi'⟩ := template_occurs hn hS' hS (h.mono fun _ h => h.symm) j₀
      (fun j => (Template.rank_le (hj j)).1) (fun i => (Template.rank_le (hle.trans (hi i))).1)
      (fun j => (Template.rank_le (hj j)).2) (fun i => (Template.rank_le (hle.trans (hi i))).2)
    exact le_antisymm (hi' ▸ hi i) hle

end HearingTetrahedra.LowContactGerm
