import HearingTetrahedra.ContactRate.ContactGeometry
import HearingTetrahedra.ContactRate.Counting

/-! # Upper counting bound on a finite simplex of contact gaps

Erasing one coordinate on a simplex of fixed total is injective. Geometric
decay is used at every strictly interior point of the minimum ball.
-/

noncomputable section
namespace HearingTetrahedra.ContactRate
open TetraGram CumulativeOrders ContactTypes
open scoped BigOperators

/-- The contacts with the attained minimum ball, including those of zero weight. -/
def rowContacts (v : Face → Point) (k : Fin 3) : Finset Face := by
  classical
  exact Finset.univ.filter (fun i => radialSlack v k i = 0)

/-- The certificate supplies a spherical contact to use as the dependent pivot. -/
theorem rowContacts_nonempty (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) : (rowContacts v k).Nonempty := by
  classical
  let w := (certificate v k).weight
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have hsum : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    have hone : ∑ i, w i = 1 := (certificate v k).simplex.2
    linarith
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
  exact (radialSlack_eq_zero_iff v hv k i).2 ((certificate v k).touches i hi)

private def dropGap {N : ℕ} (a : Face) (x : Face → Fin (N+1)) (i : Face) :
    Fin (N+1) := if i = a then 0 else x i

private theorem dropGap_inj {N : ℕ} (a : Face) (s : Finset (Face → Fin (N+1)))
    (hs : ∀ x ∈ s, (∑ i, (x i).val) = N) :
    Set.InjOn (dropGap a) (s : Set (Face → Fin (N+1))) := by
  classical
  intro x hx y hy hxy
  have ho (i : Face) (hi : i ≠ a) : x i = y i := by
    simpa only [dropGap, if_neg hi] using congrFun hxy i
  have he : (∑ i ∈ Finset.univ.erase a, (x i).val) =
      ∑ i ∈ Finset.univ.erase a, (y i).val :=
    Finset.sum_congr rfl (fun i hi => congrArg Fin.val (ho i (Finset.mem_erase.mp hi).1))
  have ex := Finset.sum_erase_add Finset.univ (fun i => (x i).val) (Finset.mem_univ a)
  have ey := Finset.sum_erase_add Finset.univ (fun i => (y i).val) (Finset.mem_univ a)
  have sx := hs x hx
  have sy := hs y hy
  funext i
  by_cases hi : i = a
  · subst i
    apply Fin.ext
    omega
  · exact ho i hi

private theorem sum_fin_as_subsum {N : ℕ} (f : ℕ → ℝ) :
    (∑ z : Fin (N+1), f z.val) = ∑ m ∈ Finset.univ.image (Fin.val (n := N+1)), f m := by
  classical
  rw [Finset.sum_image]
  exact fun _ _ _ _ h => Fin.ext h

/-- A fixed positive quadratic coefficient works for all durations in one row. -/
theorem gap_upper_loss (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (N : ℕ) (_ : 0 < N) (g : Face → ℝ),
      (∑ i, g i) = (N : ℝ) →
      (∑ i, (g i * radialSlack v k i +
        b * (g i - (N : ℝ)*(certificate v k).weight i)^2 / (N : ℝ))) ≤
        (N : ℝ)*normalizedRadius v k^2 - gapExponent (normalizedPoints v k) g N := by
  obtain ⟨c,hc,hq⟩ := normalized_gap_coercive v hv k
  let b := min c 1
  refine ⟨b, lt_min hc zero_lt_one, min_le_right _ _, ?_⟩
  intro N hN g hg
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  let d := fun i : Face => g i - (N : ℝ)*(certificate v k).weight i
  have hd : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hg,
      (certificate v k).simplex.2, mul_one, sub_self]
  have hquad := hq d hd
  have hscaled := mul_le_mul_of_nonneg_right (min_le_left c 1)
     (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (d i)))
  have hb : (b * ∑ i, (d i)^2) / (N : ℝ) ≤
      ‖mean (normalizedPoints v k) d‖^2 / (N : ℝ) :=
    div_le_div_of_nonneg_right (hscaled.trans hquad) hpos.le
  rw [normalized_gapVariance v k g hpos hg]
  change (∑ i, (g i * radialSlack v k i + b * (d i)^2/(N : ℝ))) ≤
    _ - (_ - _ - ‖mean (normalizedPoints v k) d‖^2 / (N : ℝ))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  linarith

/-- Count every spherical contact except the dependent pivot. An attained
contact with zero barycentric weight is still counted. -/
theorem row_gap_partition_upper (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (a : Face) (ha : a ∈ rowContacts v k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 0 < N) (s : Finset (Face → Fin (N+1))),
      (∀ x ∈ s, (∑ i, (x i).val) = N) →
      (∑ x ∈ s, Real.exp (gapExponent (normalizedPoints v k)
        (fun i => ((x i).val : ℝ)) N)) ≤
      Real.exp ((N : ℝ)*normalizedRadius v k^2) * C *
        (Real.sqrt (N : ℝ))^((rowContacts v k).card-1) := by
  classical
  obtain ⟨b,hb,hb1,hpoint⟩ := gap_upper_loss v hv k
  let δ := radialSlack v k
  let w := (certificate v k).weight
  let F := (rowContacts v k).erase a
  let K (i : Face) : ℝ := if i = a then 1 else if i ∈ F then
    4*Real.exp (5/4 : ℝ)/Real.sqrt b else 1/(1-Real.exp (-(δ i)))
  have off (i : Face) (h : i ≠ a) (hn : i ∉ F) : 0 < δ i := by
    refine lt_of_le_of_ne (radialSlack_nonneg v hv k i) ?_
    intro he
    apply hn
    exact Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he.symm⟩⟩
  have kpos (i : Face) : 0 < K i := by
    by_cases hi : i = a
    · simp [K,hi]
    by_cases hf : i ∈ F
    · simp only [K, if_neg hi, if_pos hf]
      positivity
    · simp only [K, if_neg hi, if_neg hf]
      exact one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (off i hi hf))))
  refine ⟨∏ i, K i, Finset.prod_pos (fun i _ => kpos i), ?_⟩
  intro N hN s hs
  let n : ℝ := N
  let B := Real.sqrt (n/b)
  have hn : 0 < n := by change (0:ℝ) < N; exact_mod_cast hN
  have hn1 : 1 ≤ n := by change (1:ℝ) ≤ N; exact_mod_cast (Nat.succ_le_of_lt hN)
  have hB : 1 ≤ B := Real.one_le_sqrt.mpr ((one_le_div hb).mpr (hb1.trans hn1))
  have hB2 : B^2 = n/b := Real.sq_sqrt (div_nonneg hn.le hb.le)
  have hBc : B = Real.sqrt n / Real.sqrt b := Real.sqrt_div hn.le b
  let pen (i : Face) (z : ℕ) : ℝ := if i = a then 0 else if i ∈ F then
    ((((z : ℝ)-n*w i)/B)^2) else (z : ℝ)*δ i
  let lane (i : Face) (z : Fin (N+1)) : ℝ :=
    if i = a ∧ z ≠ 0 then 0 else Real.exp (-(pen i z.val))
  have hcap (x : Face → Fin (N+1)) (hx : x ∈ s) :
      Real.exp (gapExponent (normalizedPoints v k) (fun i => ((x i).val : ℝ)) n -
        n*normalizedRadius v k^2) ≤ ∏ i, lane i (dropGap a x i) := by
    let g (i : Face) : ℝ := (x i).val
    have gs : ∑ i, g i = n := by
      change (∑ i, ((x i).val : ℝ)) = (N : ℝ)
      exact_mod_cast hs x hx
    have full := hpoint N hN g gs
    have each (i : Face) : pen i (x i).val ≤
        g i * δ i + b * (g i-n*w i)^2/n := by
      have L : 0 ≤ g i * δ i :=
        mul_nonneg (Nat.cast_nonneg _) (radialSlack_nonneg v hv k i)
      have D : 0 ≤ b * (g i-n*w i)^2/n := by positivity
      by_cases hi : i = a
      · simpa only [pen, if_pos hi] using add_nonneg L D
      by_cases fi : i ∈ F
      · have sq : ((g i-n*w i)/B)^2 = b*(g i-n*w i)^2/n := by
          rw [div_pow,hB2]
          field_simp [hb.ne',hn.ne']
        change (if i = a then 0 else if i ∈ F then ((g i-n*w i)/B)^2 else g i*δ i) ≤ _
        rw [if_neg hi,if_pos fi,sq]
        linarith
      · change (if i = a then 0 else if i ∈ F then ((g i-n*w i)/B)^2 else g i*δ i) ≤ _
        rw [if_neg hi,if_neg fi]
        linarith
    have tot := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans full
    have prod : (∏ i, lane i (dropGap a x i)) =
        Real.exp (-(∑ i, pen i (x i).val)) := by
      rw [← Finset.sum_neg_distrib,Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = a
      · subst i
        simp [lane,dropGap,pen]
      · simp [lane,dropGap,hi]
    rw [prod]
    apply Real.exp_le_exp.mpr
    change gapExponent (normalizedPoints v k) g n - n*normalizedRadius v k^2 ≤ _
    linarith only [tot]

  let price (i : Face) : ℝ := K i * (if i ∈ F then Real.sqrt n else 1)
  have prices (i : Face) : (∑ z, lane i z) ≤ price i := by
    by_cases hi : i = a
    · subst i
      have E : (fun z : Fin (N+1) => lane a z) =
          (fun z : Fin (N+1) => if z=0 then (1:ℝ) else 0) := by
        funext z
        by_cases hz : z = 0 <;> simp [lane,pen,hz]
      change (∑ z, (fun z : Fin (N+1) => lane a z) z) ≤ _
      rw [E]
      simp [price,K,F]
    by_cases hf : i ∈ F
    · let μ := n*w i
      have hμ : 0 ≤ μ := mul_nonneg hn.le ((certificate v k).simplex.1 i)
      have l : (∑ z : Fin (N+1), Real.exp (-((((z.val : ℝ)-μ)/B)^2))) ≤
          4 * Real.exp (5/4 : ℝ) * B := by
        rw [sum_fin_as_subsum (fun z : ℕ => Real.exp (-((((z : ℝ)-μ)/B)^2)))]
        exact shifted_gaussian_subsum _ ⌊μ⌋₊ hB (Nat.abs_floor_sub_le hμ)
      change (∑ z : Fin (N+1), lane i z) ≤ price i
      simp only [lane,pen,hi,false_and,ite_false,hf,ite_true,price,K]
      calc
        _ ≤ _ := l
        _ = _ := by rw [hBc]; ring
    · have er : Real.exp (-(δ i)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (off i hi hf))
      have l := geometric_subsum (Finset.univ.image (Fin.val (n := N+1)))
        (Real.exp_pos (-(δ i))).le er
      rw [← sum_fin_as_subsum (fun z : ℕ => (Real.exp (-(δ i)))^z)] at l
      change (∑ z : Fin (N+1), lane i z) ≤ price i
      simp only [lane,pen,hi,false_and,ite_false,hf,price,K,mul_one]
      calc
        _ = ∑ z : Fin (N+1), (Real.exp (-(δ i)))^z.val := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ _ := l
  have lane_nonneg (i : Face) (z : Fin (N+1)) : 0 ≤ lane i z := by
    dsimp only [lane]
    split_ifs <;> positivity
  have budget : (∏ i, price i) = (∏ i, K i) * (Real.sqrt n)^((rowContacts v k).card-1) := by
    have hc : F.card = (rowContacts v k).card-1 := Finset.card_erase_of_mem ha
    have inner : (∏ i : Face, if i ∈ F then Real.sqrt n else 1) =
        (Real.sqrt n)^F.card := by
      rw [Finset.prod_ite_mem]
      simp
    simp only [price, Finset.prod_mul_distrib,inner,hc]
  have count : (∑ x ∈ s, Real.exp
      (gapExponent (normalizedPoints v k) (fun i => ((x i).val : ℝ)) n - n*normalizedRadius v k^2))
      ≤ (∏ i, price i) := by
    calc
      _ ≤ ∑ x ∈ s, ∏ i, lane i (dropGap a x i) := Finset.sum_le_sum hcap
      _ = ∑ y ∈ s.image (dropGap a), ∏ i, lane i (y i) := by
        rw [Finset.sum_image (dropGap_inj a s hs)]
      _ ≤ _ := sum_le_product_of_lane_bounds _ _ lane price lane_nonneg (fun _ _ => le_rfl) prices
  rw [budget] at count
  let q := n*normalizedRadius v k^2
  have reinsert (z : ℝ) : Real.exp z = Real.exp q * Real.exp (z-q) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = Real.exp q * (∑ x ∈ s, Real.exp
      (gapExponent (normalizedPoints v k) (fun i => ((x i).val : ℝ)) n - q)) := by
       rw [Finset.mul_sum]
       exact Finset.sum_congr rfl fun x _ => reinsert _
    _ ≤ Real.exp q * ((∏ i, K i) * (Real.sqrt n)^((rowContacts v k).card-1)) :=
       mul_le_mul_of_nonneg_left count (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc]

/-- Restoring the independent origin index multiplies the bound by exactly
 the number of translates; the dependent pivot contributes no factor. -/
theorem row_gap_origin_upper (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 0 < N) (s : Finset (Face → Fin (N+1))),
      (∀ x ∈ s, (∑ i, (x i).val) = N) →
      (∑ _u : Fin N, ∑ x ∈ s, Real.exp (gapExponent (normalizedPoints v k)
        (fun i => ((x i).val : ℝ)) N)) ≤
      (N : ℝ) * (Real.exp ((N : ℝ)*normalizedRadius v k^2) * C *
        (Real.sqrt (N : ℝ))^((rowContacts v k).card-1)) := by
  obtain ⟨a, ha⟩ := rowContacts_nonempty v hv k
  obtain ⟨C,hC,hu⟩ := row_gap_partition_upper v hv k a ha
  refine ⟨C,hC,?_⟩
  intro N hN s hs
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    mul_le_mul_of_nonneg_left (hu N hN s hs) (Nat.cast_nonneg N : (0:ℝ) ≤ N)

end HearingTetrahedra.ContactRate
