import HearingTetrahedra.Wave.LocalModel.FormDomain

/-!
# The space of sources with a given resolvent

Weak solutions of `(A + l²) w = u` are linear in `u` and, for `l ≥ 1`, bounded by `u` together
with their gradients. Hence a bounded operator is the weak resolvent as soon as it is so on a
dense set of sources.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions InnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.LocalModel

variable {U : Opens Point} {w w' u u' : Ambient ℂ} {G G' : Ambient Jet} {l : ℝ}

/-- Test functions lie in the form domain. -/
theorem inForm_test (f : 𝓓(U, ℂ)) : InForm U (testLp U f) (gradientLp U f) :=
  subset_closure ⟨f, rfl⟩

/-- The form domain is closed under addition. -/
theorem InForm.add (h : InForm U w G) (h' : InForm U w' G') : InForm U (w + w') (G + G') := by
  have hc : Continuous fun p : (Ambient ℂ × Ambient Jet) × (Ambient ℂ × Ambient Jet) =>
      p.1 + p.2 := by fun_prop
  refine map_mem_closure₂ (f := fun p q : Ambient ℂ × Ambient Jet => p + q) hc h h' ?_
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f + g, by simp only [map_add, Prod.mk_add_mk]⟩

/-- The form domain is closed under multiplication by constants. -/
theorem InForm.smul (c : ℂ) (h : InForm U w G) : InForm U (c • w) (c • G) := by
  have hc : Continuous fun p : Ambient ℂ × Ambient Jet => c • p := by fun_prop
  refine map_mem_closure (f := fun p : Ambient ℂ × Ambient Jet => c • p) hc h ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨c • f, by simp only [map_smul, Prod.smul_mk]⟩

/-- The zero pair lies in the form domain. -/
theorem inForm_zero : InForm U 0 0 := by
  have h := inForm_test (0 : 𝓓(U, ℂ))
  rwa [map_zero, map_zero] at h

/-- The form domain is closed under limits. -/
theorem InForm.of_tendsto {w' : ℕ → Ambient ℂ} {G' : ℕ → Ambient Jet}
    (h : ∀ n, InForm U (w' n) (G' n)) (hw : Tendsto w' atTop (𝓝 w))
    (hG : Tendsto G' atTop (𝓝 G)) : InForm U w G :=
  isClosed_closure.mem_of_tendsto (hw.prodMk_nhds hG) (.of_forall h)

/-- Sums of solutions solve the equation for the sum of the sources. -/
theorem Resolves.add (h : Resolves U l u w G) (h' : Resolves U l u' w' G') :
    Resolves U l (u + u') (w + w') (G + G') := by
  refine ⟨h.inForm.add h'.inForm, fun f => ?_⟩
  rw [inner_add_right, inner_add_right, inner_add_right]
  linear_combination h.weak f + h'.weak f

/-- Multiples of solutions solve the equation for the multiple of the source. -/
theorem Resolves.smul (c : ℂ) (h : Resolves U l u w G) :
    Resolves U l (c • u) (c • w) (c • G) := by
  refine ⟨h.inForm.smul c, fun f => ?_⟩
  rw [inner_smul_right, inner_smul_right, inner_smul_right]
  linear_combination c * h.weak f

/-- The zero solution. -/
theorem resolves_zero : Resolves U l 0 0 0 :=
  ⟨inForm_zero, fun f => by simp⟩

/-- For `l ≥ 1` the solution and its gradient are bounded by the source. -/
theorem Resolves.bound (h : Resolves U l u w G) (hl : 1 ≤ l) : ‖w‖ ≤ ‖u‖ ∧ ‖G‖ ≤ ‖u‖ := by
  have h1 := congrArg Complex.re (h.pair h.inForm)
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) G
  have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [RCLike.re_to_complex] at h2 h3
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, h2, h3] at h1
  have h4 : (⟪w, u⟫_ℂ).re ≤ ‖w‖ * ‖u‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have h5 : ‖w‖ ^ 2 ≤ l ^ 2 * ‖w‖ ^ 2 := le_mul_of_one_le_left (by positivity) hl2
  have hw : ‖w‖ ≤ ‖u‖ := by
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg u
    · apply le_of_mul_le_mul_left _ h0
      nlinarith [sq_nonneg ‖G‖]
  refine ⟨hw, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg u), sq_nonneg ‖w‖]

/-- Weak solutions are unique. -/
theorem Resolves.unique (h : Resolves U l u w G) (h' : Resolves U l u w' G') (hl : 1 ≤ l) :
    w = w' := by
  have h1 := ((h.add (h'.smul (-1))).bound hl).1
  rw [neg_one_smul, neg_one_smul, add_neg_cancel, norm_zero, ← sub_eq_add_neg] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- The sources for which a given bounded operator is the weak resolvent. -/
def solvedBy (U : Opens Point) (l : ℝ) (R : Ambient ℂ →L[ℂ] Ambient ℂ) :
    Submodule ℂ (Ambient ℂ) where
  carrier := {u | ∃ G, Resolves U l u (R u) G}
  add_mem' := by
    rintro u u' ⟨G, h⟩ ⟨G', h'⟩
    exact ⟨G + G', by rw [map_add]; exact h.add h'⟩
  zero_mem' := ⟨0, by rw [map_zero]; exact resolves_zero⟩
  smul_mem' := by
    rintro c u ⟨G, h⟩
    exact ⟨c • G, by rw [map_smul]; exact h.smul c⟩

/-- The sources for which a bounded operator is the weak resolvent form a closed set. -/
theorem isClosed_solvedBy (R : Ambient ℂ →L[ℂ] Ambient ℂ) (hl : 1 ≤ l) :
    IsClosed (solvedBy U l R : Set (Ambient ℂ)) := by
  apply IsSeqClosed.isClosed
  intro s u hs hu
  choose A hA using hs
  have hdiff (m n : ℕ) : dist (A m) (A n) ≤ dist (s m) (s n) := by
    have h1 := (hA m).add ((hA n).smul (-1))
    have h2 := (h1.bound hl).2
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← dist_eq_norm,
      ← dist_eq_norm] at h2
  have hc : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hdiff m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨A', hA'⟩ := cauchySeq_tendsto_of_complete hc
  have hR : Tendsto (fun n => R (s n)) atTop (𝓝 (R u)) := (R.continuous.tendsto u).comp hu
  refine ⟨A', InForm.of_tendsto (fun n => (hA n).inForm) hR hA', fun f => ?_⟩
  have h1 : Tendsto (fun n => ⟪gradientLp U f, A n⟫_ℂ + (l : ℂ) ^ 2 * ⟪testLp U f, R (s n)⟫_ℂ)
      atTop (𝓝 (⟪gradientLp U f, A'⟫_ℂ + (l : ℂ) ^ 2 * ⟪testLp U f, R u⟫_ℂ)) :=
    (tendsto_const_nhds.inner hA').add ((tendsto_const_nhds.inner hR).const_mul _)
  have h2 : Tendsto (fun n => ⟪testLp U f, s n⟫_ℂ) atTop (𝓝 ⟪testLp U f, u⟫_ℂ) :=
    tendsto_const_nhds.inner hu
  exact tendsto_nhds_unique (h1.congr fun n => (hA n).weak f) h2

/-- A bounded operator that is the weak resolvent on a set with dense span is the weak
resolvent. -/
theorem exists_resolves_of_dense (R : Ambient ℂ →L[ℂ] Ambient ℂ) (hl : 1 ≤ l)
    {S : Set (Ambient ℂ)} (hS : S ⊆ solvedBy U l R)
    (hd : (Submodule.span ℂ S).topologicalClosure = ⊤) (u : Ambient ℂ) :
    ∃ G, Resolves U l u (R u) G := by
  have h1 : (Submodule.span ℂ S).topologicalClosure ≤ solvedBy U l R :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS) (isClosed_solvedBy R hl)
  rw [hd] at h1
  exact h1 Submodule.mem_top

/-- A square integrable function that vanishes on `U` has the zero solution. -/
theorem resolves_of_ae_zero (h : ∀ᵐ x, x ∈ (U : Set Point) → u x = 0) :
    Resolves U l u 0 0 := by
  refine ⟨inForm_zero, fun f => ?_⟩
  rw [inner_zero_right, inner_zero_right, mul_zero, add_zero, L2.inner_def]
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [h, coeFn_testLp f] with x h1 h2
  by_cases hx : x ∈ (U : Set Point)
  · rw [h1 hx, inner_zero_right, Pi.zero_apply]
  · have h3 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)
    rw [h2, h3, inner_zero_left, Pi.zero_apply]

end HearingTetrahedra.Wave.LocalModel
