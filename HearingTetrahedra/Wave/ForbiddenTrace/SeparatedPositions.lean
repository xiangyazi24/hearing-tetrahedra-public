import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.Pieces
import HearingTetrahedra.Wave.ForbiddenTrace.FiniteSpeed

/-!
# The budget of a box with two separated consecutive positions

If in one box two consecutive positions are farther apart than the delay between them,
and the spare gap is another one, then every complementary word of the box is small: the
wave between the two marks is controlled by finite speed. This gives `BoxBlockBound`
with a constant independent of the frequency.
-/

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology InnerProductSpace BigOperators SchwartzMap FourierTransform ContDiff
  ComplexConjugate
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutBox

open PeriodicTrace ForbiddenArc CutWord

variable {m : ℕ}

/-- If one adjacent pair of marks around a half wave other than the spare one is small,
so is the whole complementary word. -/
theorem norm_complement_le_of_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {W ε : ℝ} (hW : 1 ≤ W) (hε : 0 ≤ ε) (V M : Fin (m+1) → H →L[ℂ] H)
    (hV : ∀ i, ‖V i‖ ≤ W) (hM : ∀ i, ‖M i‖ ≤ 1) {t j : Fin (m+1)} (hj : j ≠ t)
    (hp : ‖(M (j+1)).comp ((V j).comp (M j))‖ ≤ ε) :
    ‖complement (fun i => (V i).comp (M i)) (M t) t‖ ≤ W ^ m * ε := by
  set T : Fin (m+1) → H →L[ℂ] H := fun i => (V i).comp (M i) with hTdef
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hT (i : Fin (m+1)) : ‖T i‖ ≤ W :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hV i) (hM i) (norm_nonneg _) hW0).trans_eq (mul_one W))
  set l0 : ℕ := (j - t - 1 : Fin (m+1)).val with hl0def
  have hcast : Fin.ofNat (m+1) l0 = j - t - 1 := by
    apply Fin.ext
    simp [Fin.ofNat, hl0def, Nat.mod_eq_of_lt (j - t - 1 : Fin (m+1)).isLt]
  have hsucc (l : ℕ) : Fin.ofNat (m+1) (l+1) = Fin.ofNat (m+1) l + 1 := by
    apply Fin.ext
    simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  have h1 : t + Fin.ofNat (m+1) (l0+1) = j := by
    rw [hsucc, hcast, sub_add_cancel, add_sub_cancel]
  have h2 : t + Fin.ofNat (m+1) (l0+1+1) = j + 1 := by
    rw [hsucc, ← add_assoc, h1]
  have hlt : l0 < m := by
    have h3 : l0 ≠ m := by
      intro h
      have h4 : (j - t - 1 : Fin (m+1)) = Fin.last m := Fin.ext h
      have h5 : j - t = 0 := by
        have h6 := congrArg (· + 1) h4
        simpa only [sub_add_cancel, Fin.last_add_one] using h6
      exact hj (sub_eq_zero.mp h5)
    have := (j - t - 1 : Fin (m+1)).isLt
    omega
  have hpath (S : ℕ → H →L[ℂ] H) (hS : ∀ l, ‖S l‖ ≤ W) (n : ℕ) : ‖path S n‖ ≤ W ^ n :=
    norm_path_le hW0 hS n
  have hS (l : ℕ) : ‖rotated T t l‖ ≤ W := hT _
  have hSl : rotated T t l0 = T j := by
    unfold rotated
    rw [h1]
  have hSl' : rotated T t (l0+1) = T (j+1) := by
    unfold rotated
    rw [h2]
  obtain ⟨c, hc⟩ : ∃ c, m = l0 + 1 + c := ⟨m - (l0+1), by omega⟩
  have hsplit : path (rotated T t) m =
      (path (fun l => rotated T t (l0+1+l)) c).comp
        ((T j).comp (path (rotated T t) l0)) := by
    conv_lhs => arg 2; rw [hc]
    rw [path_add]
    rw [← hSl]
    rfl
  unfold complement
  rw [hsplit]
  rcases c with _ | c
  · have h3 : j + 1 = t := by
      have h4 : Fin.ofNat (m+1) (l0+1+1) = 0 := by
        have h5 : l0+1+1 = m+1 := by omega
        apply Fin.ext
        simp [Fin.ofNat, h5]
      rw [← h2, h4, add_zero]
    have h6 : (M t).comp ((path (fun l => rotated T t (l0+1+l)) 0).comp
        ((T j).comp (path (rotated T t) l0))) =
        ((M (j+1)).comp ((V j).comp (M j))).comp (path (rotated T t) l0) := by
      rw [h3]
      rfl
    rw [h6]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hp (hpath _ hS l0) (norm_nonneg _) hε).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW hlt.le) hε
  · have hfirst : path (fun l => rotated T t (l0+1+l)) (c+1) =
        (path (fun l => rotated T t (l0+1+(1+l))) c).comp (T (j+1)) := by
      rw [add_comm c 1, path_add]
      congr 1
    have h6 : (M t).comp ((path (fun l => rotated T t (l0+1+l)) (c+1)).comp
        ((T j).comp (path (rotated T t) l0))) =
        (M t).comp ((path (fun l => rotated T t (l0+1+(1+l))) c).comp
          ((V (j+1)).comp (((M (j+1)).comp ((V j).comp (M j))).comp
            (path (rotated T t) l0)))) := by
      rw [hfirst]
      rfl
    rw [h6]
    have hin := (ContinuousLinearMap.opNorm_comp_le ((M (j+1)).comp ((V j).comp (M j)))
      (path (rotated T t) l0)).trans (mul_le_mul hp (hpath _ hS l0) (norm_nonneg _) hε)
    have h7 := (ContinuousLinearMap.opNorm_comp_le (V (j+1))
      (((M (j+1)).comp ((V j).comp (M j))).comp (path (rotated T t) l0))).trans
      (mul_le_mul (hV _) hin (norm_nonneg _) hW0)
    have h8 := (ContinuousLinearMap.opNorm_comp_le
      (path (fun l => rotated T t (l0+1+(1+l))) c) _).trans
      (mul_le_mul (hpath _ (fun l => hS _) c) h7 (norm_nonneg _) (pow_nonneg hW0 _))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hM t) h8 (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    have h9 : W ^ c * (W * (ε * W ^ l0)) = W ^ (c+1+l0) * ε := by
      rw [pow_add, pow_succ]
      ring
    rw [h9]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (by omega)) hε

variable {U : Opens Point} (B : DirichletEigenbasis U) (w : MarkedPoint m → ℂ)
  (hw : JointTest w) (o : BoxCoord m → ℝ) (β : BoxCutoffs w hw o)

/-- Consecutive positions of the box are farther apart than the delay between them: the
buffers of the delay `j` live in `[-τ, τ]`, and the buffered boxes of the positions `j`
and `j + 1` are at least `ρ > τ` apart. -/
structure SeparatedPair (j : Fin (m+1)) (τ ρ : ℝ) : Prop where
  /-- The time bound is nonnegative. -/
  nonneg : 0 ≤ τ
  /-- The separation is strictly larger than the time bound. -/
  lt : τ < ρ
  /-- The delay buffer is supported up to the time bound. -/
  delay : tsupport (β.val (Sum.inr j)) ⊆ Icc (-τ) τ
  /-- The two buffered position boxes are far apart. -/
  far : ∀ x y : Point, (∀ d, β.val (Sum.inl (j,d)) (x d) ≠ 0) →
    (∀ d, β.val (Sum.inl (j+1,d)) (y d) ≠ 0) → ρ ≤ dist x y

private theorem bound_nonneg (η : 𝓢(ℝ, ℂ)) (p : ℕ) : 0 ≤ angularBound η 0 p :=
  (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay η p 0)

private theorem site_ne_zero {n : BoxCoord m → ℤ} {i : Fin (m+1)} {x : Point}
    (h : site w hw o β n i x ≠ 0) (d : Fin 3) : β.val (Sum.inl (i,d)) (x d) ≠ 0 := by
  intro h0
  refine h (Finset.prod_eq_zero (Finset.mem_univ d) ?_)
  simp [factor, h0]

private theorem hasCompactSupport_site (n : BoxCoord m → ℤ) (i : Fin (m+1)) :
    HasCompactSupport (site w hw o β n i) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hK : IsCompact (e.symm '' Set.univ.pi fun d => tsupport (β.val (Sum.inl (i,d)))) :=
    (isCompact_univ_pi fun d => (β.compact _).isCompact).image e.symm.continuous
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h
  refine hx ⟨e x, fun d _ => subset_tsupport _ ?_, e.symm_apply_apply x⟩
  exact site_ne_zero w hw o β h d

/-- The two marks around the half wave of a separated pair give a rapidly small operator,
with a polynomial loss in the Fourier mode. -/
theorem norm_separated_pair_le (hU : Bornology.IsBounded (U : Set Point)) {j : Fin (m+1)}
    {τ ρ : ℝ} (hs : SeparatedPair w hw o β j τ ρ) (M : ℕ) {k : ℝ} (hk : 1 ≤ k)
    (n : BoxCoord m → ℤ) :
    ‖(markOp (U := U) w hw o β n (j+1)).comp
        ((diagMultiplier B.basis (gapSymbol B w hw o β n k j)).comp
          (markOp w hw o β n j))‖ ≤
      (angularBound (window w hw o β j) 0 M + angularBound (window w hw o β j) 0 0) *
        (1 + 2 * Real.pi * ‖integerFrequency n‖) ^ M / k ^ M := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hπ := Real.pi_pos
  set η := window w hw o β j with hη
  set c : ℝ := k + 2 * Real.pi * n (Sum.inr j) with hcdef
  set z : ℝ := 2 * Real.pi * |(n (Sum.inr j) : ℝ)| with hz
  have hz0 : 0 ≤ z := by positivity
  have hzN : z ≤ 2 * Real.pi * ‖integerFrequency n‖ :=
    mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (integerFrequency n) (Sum.inr j))
      (by positivity)
  have hzc : k - z ≤ c := by
    have h := neg_abs_le (n (Sum.inr j) : ℝ)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
    rw [hcdef, hz]
    linarith
  have hb0 := bound_nonneg η 0
  have hbM := bound_nonneg η M
  have hkN : (1 + z) ^ M ≤ (1 + 2 * Real.pi * ‖integerFrequency n‖) ^ M :=
    pow_le_pow_left₀ (by positivity) (by linarith) M
  suffices h : ‖(markOp (U := U) w hw o β n (j+1)).comp
      ((diagMultiplier B.basis (gapSymbol B w hw o β n k j)).comp (markOp w hw o β n j))‖ ≤
      (angularBound η 0 M + angularBound η 0 0) * (1 + z) ^ M / k ^ M by
    refine h.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hk0.le _))
    exact mul_le_mul_of_nonneg_left hkN (add_nonneg hbM hb0)
  rw [le_div_iff₀ (pow_pos hk0 _)]
  rcases le_or_gt 0 c with hc | hc
  · have htime : tsupport η ⊆ Icc (-τ) τ := by
      refine subset_trans ?_ hs.delay
      exact tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _
    have h := norm_mark_halfWave_mark_le hU B η hs.nonneg hs.lt htime
      (contDiff_site w hw o β n j) (norm_site_le w hw o β n j)
      (hasCompactSupport_site w hw o β n j) (contDiff_site w hw o β n (j+1))
      (norm_site_le w hw o β n (j+1)) (hasCompactSupport_site w hw o β n (j+1))
      (fun x y hx hy => hs.far x y (site_ne_zero w hw o β hx) (site_ne_zero w hw o β hy)) hc M
    have hk1 : k ≤ (1 + c) * (1 + z) := by
      rcases le_total z k with h' | h'
      · have h2 : (1 + (k - z)) * (1 + z) ≤ (1 + c) * (1 + z) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 := mul_nonneg (sub_nonneg.mpr h') hz0
        nlinarith
      · have h2 := mul_nonneg hc hz0
        nlinarith
    change ‖(physicalScalarFactor U (site w hw o β n (j+1))).comp
      ((diagMultiplier B.basis (spareSymbol B η c (-1))).comp
        (physicalScalarFactor U (site w hw o β n j)))‖ * k ^ M ≤ _
    refine (mul_le_mul h (pow_le_pow_left₀ hk0.le hk1 M) (pow_nonneg hk0.le _)
      (div_nonneg hbM (by positivity))).trans ?_
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero M (by linarith : (1:ℝ) + c ≠ 0))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb0) (by positivity)
  · have hkz : k ≤ 1 + z := by linarith
    have hsym : ‖diagMultiplier B.basis (gapSymbol B w hw o β n k j)‖ ≤ angularBound η 0 0 := by
      refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun p => ?_)
      have h := angularWindow_decay η 0 (c - eigenFrequency B p)
      rw [pow_zero, one_mul] at h
      rwa [gapSymbol_apply]
    have h : ‖(markOp (U := U) w hw o β n (j+1)).comp
        ((diagMultiplier B.basis (gapSymbol B w hw o β n k j)).comp
          (markOp w hw o β n j))‖ ≤ angularBound η 0 0 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (norm_markOp_le w hw o β n (j+1))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hsym (norm_markOp_le w hw o β n j)
            (ContinuousLinearMap.opNorm_nonneg _) hb0))
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq ?_
      ring
    refine (mul_le_mul h (pow_le_pow_left₀ hk0.le hkz M) (pow_nonneg hk0.le _) hb0).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hbM) (by positivity)

/-- Every complementary word of a box with a separated pair away from the spare gap is
rapidly small, with a constant independent of the frequency and of the Fourier mode. -/
theorem exists_complement_bound_of_separated (hU : Bornology.IsBounded (U : Set Point))
    {t j : Fin (m+1)} (hj : j ≠ t) {τ ρ : ℝ} (hs : SeparatedPair w hw o β j τ ρ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ n : BoxCoord m → ℤ,
      ‖complement (stepOp B w hw o β n k) (markOp w hw o β n t) t‖ ≤
        C * (1 + 2 * Real.pi * ‖integerFrequency n‖) ^ M / k ^ M := by
  set D : ℝ := angularBound (window w hw o β j) 0 M +
    angularBound (window w hw o β j) 0 0 with hD
  have hD0 : 0 ≤ D := add_nonneg (bound_nonneg _ _) (bound_nonneg _ _)
  have hW : 1 ≤ wordBound w hw o β :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => bound_nonneg _ _)
  have hW0 := wordBound_nonneg w hw o β
  refine ⟨wordBound w hw o β ^ m * D, mul_nonneg (pow_nonneg hW0 _) hD0, fun k hk n => ?_⟩
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hsym (i : Fin (m+1)) : ‖diagMultiplier B.basis (gapSymbol B w hw o β n k i)‖ ≤
      wordBound w hw o β := by
    refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun p => ?_)
    have h := angularWindow_decay (window w hw o β i) 0
      (k + 2 * Real.pi * n (Sum.inr i) - eigenFrequency B p)
    rw [pow_zero, one_mul] at h
    rw [gapSymbol_apply]
    refine h.trans ?_
    exact (Finset.single_le_sum (f := fun i => angularBound (window w hw o β i) 0 0)
      (fun _ _ => bound_nonneg _ _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h := norm_complement_le_of_pair (m := m) hW
    (ε := D * (1 + 2 * Real.pi * ‖integerFrequency n‖) ^ M / k ^ M)
    (div_nonneg (mul_nonneg hD0 (by positivity)) (pow_nonneg hk0.le _))
    (fun i => diagMultiplier B.basis (gapSymbol B w hw o β n k i))
    (fun i => markOp (U := U) w hw o β n i) hsym (norm_markOp_le w hw o β n) hj
    (norm_separated_pair_le B w hw o β hU hs M hk n)
  refine h.trans_eq ?_
  ring

end HearingTetrahedra.Wave.ForbiddenTrace.CutBox
