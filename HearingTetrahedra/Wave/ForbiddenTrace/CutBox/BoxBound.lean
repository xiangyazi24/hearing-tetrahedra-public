import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.Pieces

/-! # The box budget from a uniform bound on the complementary words

The complementary words depend on the test only through the buffers. A bound
`C k^-(N+3) (1+‖n‖)^p` on them, uniform over the Fourier modes `n`, implies the
block budget for every amplitude which the buffers capture, linearly in a
derivative bound of the amplitude. -/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap FourierTransform ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox
open PeriodicTrace ForbiddenArc CutWord

variable {m : ℕ}

/-- The zero test, used to name buffers independently of any amplitude. -/
theorem jointTest_zero : JointTest (0 : MarkedPoint m → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

/-- Buffers in every coordinate. -/
abbrev Buffers (o : BoxCoord m → ℝ) := BoxCutoffs (0 : MarkedPoint m → ℂ) jointTest_zero o

/-- Buffers which equal one on the support of a test serve as its box cutoffs. -/
def Buffers.attach {o : BoxCoord m → ℝ} (β : Buffers o) {w : MarkedPoint m → ℂ}
    (hw : JointTest w) (h : ∀ q, ∀ z ∈ tsupport w, β.val q (coord z q) = 1) :
    BoxCutoffs w hw o :=
  ⟨β.val, β.smooth, β.compact, β.support, β.range, h⟩

theorem Buffers.inBox {o : BoxCoord m → ℝ} (β : Buffers o) {w : MarkedPoint m → ℂ}
    (h : ∀ q, ∀ z ∈ tsupport w, β.val q (coord z q) = 1) : InBox o w := by
  intro z hz q
  refine β.support q (subset_tsupport _ ?_)
  rw [Function.mem_support, h q z hz]
  exact one_ne_zero

/-- The uniform bound on the complementary words of the spare gap `t`. -/
def ComplementBound {U : Opens Point} (B : DirichletEigenbasis U) (o : BoxCoord m → ℝ)
    (β : Buffers o) (t : Fin (m+1)) (M p : ℕ) (C : ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∀ n : BoxCoord m → ℤ,
    ‖complement (stepOp B 0 jointTest_zero o β n k)
        (markOp (U := U) 0 jointTest_zero o β n t) t‖ * k^M ≤
      C * (1 + ‖integerFrequency n‖)^p

private theorem summable_prod_fin {g : ℤ → ℝ} (hg : Summable g) (h0 : ∀ a, 0 ≤ g a) :
    ∀ d : ℕ, Summable (fun x : Fin d → ℤ => ∏ i, g (x i))
  | 0 => Summable.of_finite
  | d+1 => by
    refine ((Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).summable_iff).mp ?_
    have h := Summable.mul_of_nonneg (f := g) (g := fun y : Fin d → ℤ => ∏ i, g (y i)) hg
      (summable_prod_fin hg h0 d) h0 (fun y => Finset.prod_nonneg fun _ _ => h0 _)
    refine h.congr (fun x => ?_)
    change _ = ∏ i : Fin (d+1), g (Fin.cons (α := fun _ => ℤ) x.1 x.2 i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private theorem summable_lattice (ι : Type) [Fintype ι] :
    Summable (fun n : ι → ℤ => ((1 + ‖integerFrequency n‖^2)^(Fintype.card ι))⁻¹) := by
  classical
  have hg : Summable (fun a : ℤ => (1 + (a:ℝ)^2)⁻¹) := by
    have h1 : Summable (fun a : ℤ => 1 / (a:ℝ)^2) :=
      Real.summable_one_div_int_pow.mpr one_lt_two
    have h2 : Summable (fun a : ℤ => if a = 0 then (1:ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun a ha => if_neg (by simpa using ha))
    refine .of_nonneg_of_le (fun a => by positivity) (fun a => ?_) (h1.add h2)
    by_cases ha : a = 0
    · subst ha
      simp
    · have h : (0:ℝ) < (a:ℝ)^2 := by
        have : (a:ℝ) ≠ 0 := by exact_mod_cast ha
        positivity
      rw [if_neg ha, add_zero, one_div]
      exact inv_anti₀ h (by linarith)
  have hp := summable_prod_fin hg (fun a => by positivity) (Fintype.card ι)
  let e := Fintype.equivFin ι
  have hp' := (e.arrowCongr (Equiv.refl ℤ)).summable_iff.mpr hp
  refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp'
  have hprod : ∏ i : Fin (Fintype.card ι),
        (1 + ((e.arrowCongr (Equiv.refl ℤ) n i : ℤ) : ℝ)^2)⁻¹ =
      ∏ q : ι, (1 + (n q : ℝ)^2)⁻¹ := by
    refine Fintype.prod_equiv e.symm _ _ (fun i => ?_)
    rfl
  change _ ≤ ∏ i : Fin (Fintype.card ι),
    (1 + ((e.arrowCongr (Equiv.refl ℤ) n i : ℤ) : ℝ)^2)⁻¹
  rw [hprod, Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun q _ => by positivity) ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun q _ => by positivity) (fun q _ => ?_)
  have h : |(n q : ℝ)| ≤ ‖integerFrequency n‖ :=
    PiLp.norm_apply_le (integerFrequency n) q
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at this
  linarith

private theorem norm_le_box {o : BoxCoord m → ℝ} {w : MarkedPoint m → ℂ} (ho : InBox o w)
    (y : EuclideanSpace ℝ (BoxCoord m)) (hy : flat y ∈ tsupport w) :
    ‖y‖ ≤ ∑ q, (|o q| + 1) := by
  have h (q : BoxCoord m) : ‖y q‖ ≤ |o q| + 1 := by
    have h1 : y q ∈ Ioo (o q) (o q + 1) := by
      have h2 := ho (flat y) hy q
      have h3 : coord (flat y) q = y q := by rcases q with q | q <;> rfl
      rwa [h3] at h2
    rw [Real.norm_eq_abs, abs_le]
    have := le_abs_self (o q)
    have := neg_abs_le (o q)
    constructor <;> linarith [h1.1, h1.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun q _ => by positivity)]
  refine le_trans (Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (h q) 2) ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun q _ => by positivity)

/-- The coordinate map from the box variables to delays and positions. -/
private def delayChart (m : ℕ) : EuclideanSpace ℝ (BoxCoord m) →L[ℝ] DelayPosition m :=
  ((ContinuousLinearMap.snd ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ)).prod
    (ContinuousLinearMap.fst ℝ (Fin (m+1) → Point) (Fin (m+1) → ℝ))).comp
      (flat (m := m)).toContinuousLinearMap

/-- Weighted Fourier coefficients of a captured amplitude are bounded by finitely
many of its derivatives. -/
theorem exists_weighted_coefficient_bound {o : BoxCoord m → ℝ} (β : Buffers o)
    (K : Set (DelayPosition m)) (M : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : CellAmplitude K ℂ) (A : ℝ), 0 ≤ A → a.BoundedBy p A →
      ∀ (hw : JointTest (fun z : MarkedPoint m => a.val (z.2, z.1))),
      (∀ q, ∀ z ∈ tsupport (fun z : MarkedPoint m => a.val (z.2, z.1)),
        β.val q (coord z q) = 1) →
      Summable (fun n : BoxCoord m → ℤ => (1 + ‖integerFrequency n‖^2)^M *
        ‖boxCoefficient (fun z => a.val (z.2, z.1)) hw n‖) ∧
      (∑' n : BoxCoord m → ℤ, (1 + ‖integerFrequency n‖^2)^M *
        ‖boxCoefficient (fun z => a.val (z.2, z.1)) hw n‖) ≤ C * A := by
  classical
  let V := EuclideanSpace ℝ (BoxCoord m)
  let s : ℕ := M + Fintype.card (BoxCoord m)
  let F : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) := FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)
  have hsem (j : ℕ) : ∃ (I : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧ ∀ f : 𝓢(V, ℂ),
      SchwartzMap.seminorm ℂ j 0 (F f) ≤
        c * (I.sup (schwartzSeminormFamily ℂ V ℂ)) f := by
    have hc : Continuous ((SchwartzMap.seminorm ℂ j 0 :
        Seminorm ℂ 𝓢(V, ℂ)).comp F.toLinearMap) :=
      ((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (j, 0)).comp F.continuous
    obtain ⟨I, c, _, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) _ hc
    exact ⟨I, c, c.coe_nonneg, fun f => h f⟩
  obtain ⟨I, c, hc, h0⟩ := hsem 0
  obtain ⟨J, d, hd, h1⟩ := hsem (2*s)
  let p : ℕ := (I ∪ J).sup Prod.snd
  let R : ℝ := 1 + ∑ q, (|o q| + 1)
  let i : ℕ := (I ∪ J).sup Prod.fst
  let E : ℝ := R^i * (1 + ‖delayChart m‖)^p
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => by positivity)
  have hE : 0 ≤ E := by positivity
  let S : ℝ := ∑' n : BoxCoord m → ℤ,
    ((1 + ‖integerFrequency n‖^2)^(Fintype.card (BoxCoord m)))⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨p, 2^s * ((c + d) * E) * S, by positivity, fun a A hA ha hw hβ => ?_⟩
  set w : MarkedPoint m → ℂ := fun z => a.val (z.2, z.1) with hwdef
  have ho : InBox o w := β.inBox hβ
  let f : 𝓢(V, ℂ) := boxTest w hw
  have hf : ⇑f = a.val ∘ delayChart m := rfl
  have hsemf (ij : ℕ × ℕ) (hij : ij ∈ I ∪ J) :
      schwartzSeminormFamily ℂ V ℂ ij f ≤ E * A := by
    change SchwartzMap.seminorm ℂ ij.1 ij.2 f ≤ E * A
    refine SchwartzMap.seminorm_le_bound ℂ ij.1 ij.2 f (mul_nonneg hE hA) (fun y => ?_)
    have hj : ij.2 ≤ p := Finset.le_sup (f := Prod.snd) hij
    have hi : ij.1 ≤ i := Finset.le_sup (f := Prod.fst) hij
    by_cases hy : y ∈ tsupport (⇑f)
    swap
    · have hz : iteratedFDeriv ℝ ij.2 (⇑f) y = 0 := by
        by_contra hne
        exact hy (support_iteratedFDeriv_subset (𝕜 := ℝ) ij.2 hne)
      rw [hz, norm_zero, mul_zero]
      exact mul_nonneg hE hA
    have hyw : flat y ∈ tsupport w :=
      tsupport_comp_subset_preimage w (flat (m := m)).continuous hy
    have hyR : ‖y‖ ≤ R := (norm_le_box ho y hyw).trans (le_add_of_nonneg_left zero_le_one)
    have hxK : delayChart m y ∈ K := by
      have h2 : y ∈ (delayChart m) ⁻¹' tsupport a.val :=
        tsupport_comp_subset_preimage a.val (delayChart m).continuous (by rwa [← hf])
      exact a.supported h2
    have hder : ‖iteratedFDeriv ℝ ij.2 (⇑f) y‖ ≤ A * (1 + ‖delayChart m‖)^p := by
      rw [hf, (delayChart m).iteratedFDeriv_comp_right a.smooth y
        (i := ij.2) (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul (ha ij.2 hj _ hxK) ?_ (by positivity) hA
      refine (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _)
        (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀ ?_ hj)
      exact le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)
    refine (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hyR _).trans
      (pow_le_pow_right₀ hR hi)) hder (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    simp only [E]
    ring
  have hsup (I' : Finset (ℕ × ℕ)) (h : I' ⊆ I ∪ J) :
      (I'.sup (schwartzSeminormFamily ℂ V ℂ)) f ≤ E * A :=
    Seminorm.finset_sup_apply_le (mul_nonneg hE hA) (fun ij hij => hsemf ij (h hij))
  have hb (n : BoxCoord m → ℤ) :
      (1 + ‖integerFrequency n‖^2)^M * ‖boxCoefficient w hw n‖ ≤
        (2^s * ((c + d) * E) * A) *
          ((1 + ‖integerFrequency n‖^2)^(Fintype.card (BoxCoord m)))⁻¹ := by
    set ξ := integerFrequency n
    have hx : boxCoefficient w hw n = F f ξ := rfl
    have e0 : ‖F f ξ‖ ≤ c * (E * A) := by
      have h := SchwartzMap.norm_le_seminorm ℂ (F f) ξ
      exact h.trans ((h0 f).trans (mul_le_mul_of_nonneg_left
        (hsup I Finset.subset_union_left) hc))
    have e1 : ‖ξ‖^(2*s) * ‖F f ξ‖ ≤ d * (E * A) := by
      have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ (F f) (2*s) ξ
      exact h.trans ((h1 f).trans (mul_le_mul_of_nonneg_left
        (hsup J Finset.subset_union_right) hd))
    have e2 : (1 + ‖ξ‖^2)^s ≤ 2^s * (1 + ‖ξ‖^(2*s)) := by
      have h := add_pow_le (zero_le_one (α := ℝ)) (sq_nonneg ‖ξ‖) s
      rw [one_pow, ← pow_mul] at h
      refine h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.sub_le s 1)) (by positivity))
    have e3 : (1 + ‖ξ‖^2)^s * ‖F f ξ‖ ≤ 2^s * ((c + d) * E) * A := by
      refine (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)).trans ?_
      have h := mul_le_mul_of_nonneg_left (add_le_add e0 e1)
        (show (0:ℝ) ≤ 2^s by positivity)
      refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))
    rw [hx, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) e3
    simp only [s]
    rw [pow_add]
    ring
  have hsL := (summable_lattice (BoxCoord m)).mul_left (2^s * ((c + d) * E) * A)
  have hsum : Summable (fun n : BoxCoord m → ℤ => (1 + ‖integerFrequency n‖^2)^M *
      ‖boxCoefficient w hw n‖) :=
    .of_nonneg_of_le (fun n => by positivity) hb hsL
  refine ⟨hsum, (hsum.tsum_le_tsum hb hsL).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left]
  change _ * S = _
  ring

/-- A uniform bound on the complementary words gives the block budget, linearly
in a derivative bound of the amplitude. -/
theorem boxBlockBound_of_complementBound {U : Opens Point} (B : DirichletEigenbasis U)
    {o : BoxCoord m → ℝ} (β : Buffers o) (t : Fin (m+1)) {r : ℝ} (hr : 0 < r)
    (K : Set (DelayPosition m)) {N p : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H : ComplementBound B o β t (N+3) p C) :
    ∃ (q : ℕ) (C' : ℝ), 0 ≤ C' ∧
      ∀ (a : CellAmplitude K ℂ) (A k : ℝ), 0 ≤ A → 1 ≤ k → a.BoundedBy q A →
      ∀ (hw : JointTest (fun z : MarkedPoint m => a.val (z.2, z.1)))
        (hβ : ∀ q, ∀ z ∈ tsupport (fun z : MarkedPoint m => a.val (z.2, z.1)),
          β.val q (coord z q) = 1),
        BoxBlockBound B (fun z => a.val (z.2, z.1)) hw o (β.attach hw hβ) k t r N (C' * A) := by
  classical
  obtain ⟨q, D, hD, Hw⟩ := exists_weighted_coefficient_bound β K (p+2)
  let W : 𝓢(ℝ, ℂ) := ((β.compact (Sum.inr t)).comp_left (g := Complex.ofReal)
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (β.smooth (Sum.inr t)))
  let P : ℝ := countingFactor ((12*r)^3)
  let Q : ℝ := angularBound W 0 6
  have hP : 0 ≤ P := by
    have : 0 ≤ ∑' n : ℕ, 1/(n:ℝ)^2 := tsum_nonneg (fun _ => by positivity)
    have hA : 0 ≤ (12*r)^3 := by positivity
    simp only [P]
    unfold countingFactor
    positivity
  have hQ : 0 ≤ Q :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay W 6 0)
  let T : ℝ := ‖(1/(2*Real.pi) : ℂ)‖
  have hT : 0 ≤ T := norm_nonneg _
  let L : ℝ := P * ((2 + 2 * Real.pi)^3 * 4) * Q * T * C * 2^p
  have hL : 0 ≤ L := by
    have := Real.pi_pos
    positivity
  refine ⟨q, L * D, mul_nonneg hL hD, fun a A k hA hk ha hw hβ => ?_⟩
  set w : MarkedPoint m → ℂ := fun z => a.val (z.2, z.1) with hwdef
  obtain ⟨hs, hle⟩ := Hw a A hA ha hw hβ
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  have hW : window w hw o (β.attach hw hβ) t = W := rfl
  unfold BoxBlockBound
  rw [hW]
  let g : ℕ → ℝ := fun u => (L * ((1 + ‖integerFrequency (modeIndex m u)‖^2)^(p+2) *
    ‖boxCoefficient w hw (modeIndex m u)‖)) / k^N
  have hg : Summable g :=
    ((hs.comp_injective (modeIndex m).injective).mul_left L).div_const _
  have hb (u : ℕ) : (P * (1 + k + |2 * Real.pi * modeIndex m u (Sum.inr t)|)^3 * Q) *
      ‖boxBlock B w hw o (β.attach hw hβ) k t u‖ ≤ g u := by
    set n := modeIndex m u with hn
    set x := ‖integerFrequency n‖ with hxdef
    have hx : 0 ≤ x := norm_nonneg _
    have h1 : (1 + k + |2 * Real.pi * n (Sum.inr t)|)^3 ≤
        (2 + 2 * Real.pi)^3 * k^3 * 4 * (1 + x^2)^2 := by
      have hp := Real.pi_pos
      have hy : |(n (Sum.inr t) : ℝ)| ≤ x :=
        PiLp.norm_apply_le (integerFrequency n) (Sum.inr t)
      have a1 : 1 + k + |2 * Real.pi * n (Sum.inr t)| ≤
          ((2 + 2 * Real.pi) * k) * (1 + x) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
        have b1 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Real.pi by positivity)
        have b2 : 1 + k + 2 * Real.pi ≤ (2 + 2 * Real.pi) * k := by nlinarith
        have b3 : 1 + k + 2 * Real.pi * x ≤ (1 + k + 2 * Real.pi) * (1 + x) := by
          have := mul_nonneg hk0.le hx
          nlinarith
        exact ((add_le_add le_rfl b1).trans b3).trans
          (mul_le_mul_of_nonneg_right b2 (by positivity))
      have a2 : (1 + x)^3 ≤ 4 * (1 + x^2)^2 := by
        have ha : (1 + x)^2 ≤ 2 * (1 + x^2) := by nlinarith [sq_nonneg (x - 1)]
        have hb : 1 + x ≤ 2 * (1 + x^2) := by nlinarith [sq_nonneg (x - 1)]
        calc (1 + x)^3 = (1 + x)^2 * (1 + x) := by ring
          _ ≤ (2 * (1 + x^2)) * (2 * (1 + x^2)) :=
            mul_le_mul ha hb (by positivity) (by positivity)
          _ = _ := by ring
      refine (pow_le_pow_left₀ (by positivity) a1 3).trans ?_
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_of_eq (by ring))
    have h2 : ‖boxBlock B w hw o (β.attach hw hβ) k t u‖ ≤
        (T * ‖boxCoefficient w hw n‖) * (C * (2^p * (1 + x^2)^p) / k^(N+3)) := by
      have c1 : ‖complement (stepOp B w hw o (β.attach hw hβ) n k)
          (markOp (U := U) w hw o (β.attach hw hβ) n t) t‖ * k^(N+3) ≤
            C * (1 + x)^p := H k hk n
      have c2 : (1 + x)^p ≤ 2^p * (1 + x^2)^p := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (x - 1)]) p
      have c3 := (le_div_iff₀ (show 0 < k^(N+3) by positivity)).mpr
        (c1.trans (mul_le_mul_of_nonneg_left c2 hC))
      unfold boxBlock
      rw [← hn]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left c3 (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hP) hQ) h2
      (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    simp only [g, L, ← hn, ← hxdef]
    rw [show k^(N+3) = k^N * k^3 from pow_add k N 3, pow_add (1 + x^2) p 2]
    field_simp
  have h0 (u : ℕ) : 0 ≤ (P * (1 + k + |2 * Real.pi * modeIndex m u (Sum.inr t)|)^3 * Q) *
      ‖boxBlock B w hw o (β.attach hw hβ) k t u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hP
      (pow_nonneg (add_nonneg (add_nonneg zero_le_one hk0.le) (abs_nonneg _)) _)) hQ)
      (ContinuousLinearMap.opNorm_nonneg _)
  have hsl : Summable (fun u => (P * (1 + k + |2 * Real.pi * modeIndex m u (Sum.inr t)|)^3 * Q) *
      ‖boxBlock B w hw o (β.attach hw hβ) k t u‖) := .of_nonneg_of_le h0 hb hg
  refine (mul_le_mul_of_nonneg_right (hsl.tsum_le_tsum hb hg) (by positivity)).trans ?_
  have hre : (∑' u, g u) = L * (∑' n : BoxCoord m → ℤ,
      (1 + ‖integerFrequency n‖^2)^(p+2) * ‖boxCoefficient w hw n‖) / k^N := by
    simp only [g]
    rw [tsum_div_const, tsum_mul_left]
    congr 2
    exact (modeIndex m).tsum_eq (fun n => (1 + ‖integerFrequency n‖^2)^(p+2) *
      ‖boxCoefficient w hw n‖)
  rw [hre, div_mul_cancel₀ _ (pow_ne_zero N hk0.ne'), mul_assoc L D A]
  exact mul_le_mul_of_nonneg_left hle hL

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
