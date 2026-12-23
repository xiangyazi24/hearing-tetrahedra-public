import HearingTetrahedra.ContactRate.UpperBound

/-! # Common exponential and polynomial scales of the physical rows -/

noncomputable section
namespace HearingTetrahedra.ContactRate
open TetraGram CumulativeOrders ContactTypes
open scoped BigOperators

/-- Maximal spherical contact count among radius-maximizing rows. -/
def winningContactCount (v : Face → Point) : ℕ :=
  (winners v).sup (fun k => (rowContacts v k).card)

/-- The row scale, without the origin factor. -/
def rowScale (v : Face → Point) (k : Fin 3) (n : ℝ) : ℝ :=
  Real.exp (n * normalizedRadius v k ^ 2) * (Real.sqrt n) ^ ((rowContacts v k).card - 1)

/-- The global scale, without the origin factor. -/
def winningScale (v : Face → Point) (n : ℝ) : ℝ :=
  Real.exp (n * Rigidity.cumulativeRadius v ^ 2) * (Real.sqrt n) ^ (winningContactCount v - 1)

private theorem winner_mem_iff (v : Face → Point) (k : Fin 3) :
    k ∈ winners v ↔ ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
  classical
  simp only [winners,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A maximizing order attaining the maximal contact count exists. -/
theorem winningContactCount_attained (v : Face → Point) :
    ∃ k ∈ winners v, (rowContacts v k).card = winningContactCount v := by
  classical
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => (certificate v j).radius) Finset.univ_nonempty
  have hqw : q ∈ winners v := (winner_mem_iff v q).2 (fun j => hq j (Finset.mem_univ j))
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (winners v)
    (fun j => (rowContacts v j).card) ⟨q,hqw⟩
  exact ⟨k,hk,le_antisymm (Finset.le_sup (f := fun j => (rowContacts v j).card) hk)
    (Finset.sup_le hmax)⟩

/-- Strict loss of the normalized physical radius off the maximizing set. -/
theorem nonwinner_radius_lt (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (hk : k ∉ winners v) : normalizedRadius v k < Rigidity.cumulativeRadius v := by
  obtain ⟨q,hq,_⟩ := winningContactCount_attained v
  have all_le := (winner_mem_iff v q).1 hq
  have hlt : (certificate v k).radius < (certificate v q).radius := by
    refine lt_of_le_of_ne (all_le k) ?_
    intro he
    exact hk ((winner_mem_iff v k).2 (fun j => (all_le j).trans_eq he.symm))
  rw [← normalizedRadius_winner hq]
  exact div_lt_div_of_pos_right hlt (mul_pos three_pos (volume_pos v hv))

/-- A positive exponential gap absorbs any fixed square-root power with
an explicit, scale-independent factorial constant. -/
theorem sqrt_power_absorbed {a A n : ℝ} (h : a < A) (hn : 1 ≤ n) (m : ℕ) :
    Real.exp (n*a) * (Real.sqrt n)^m ≤
      ((m.factorial : ℝ)/(A-a)^m) * Real.exp (n*A) := by
  let d := A-a
  have hd : 0 < d := sub_pos.mpr h
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hn)
  have en : (n*d)^m ≤ Real.exp (n*d) * (m.factorial : ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp _ (mul_nonneg hn0 hd.le) m)
  have hp : n^m ≤ ((m.factorial:ℝ)/d^m)*Real.exp (n*d) := by
    calc
      n^m = (n*d)^m/d^m := by rw [mul_pow]; field_simp [hd.ne']
      _ ≤ (Real.exp (n*d)*(m.factorial:ℝ))/d^m :=
        div_le_div_of_nonneg_right en (pow_nonneg hd.le _)
      _ = _ := by ring
  calc
    _ ≤ Real.exp (n*a)*(((m.factorial:ℝ)/d^m)*Real.exp (n*d)) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Real.sqrt_nonneg n) hs m).trans hp)
        (Real.exp_pos _).le
    _ = ((m.factorial:ℝ)/d^m)*(Real.exp (n*a)*Real.exp (n*d)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      have e : n*a+n*d = n*A := by dsimp only [d]; ring
      rw [e]

/-- A submaximal row can have more contacts than every maximizer. Its
exponential loss still bounds it by the global scale. -/
theorem rowScale_le_winningScale (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℝ, 1 ≤ n → rowScale v k n ≤ K * winningScale v n := by
  classical
  by_cases hk : k ∈ winners v
  · refine ⟨1,zero_lt_one,?_⟩
    intro n hn
    have e : (rowContacts v k).card ≤ winningContactCount v :=
      Finset.le_sup (f := fun j => (rowContacts v j).card) hk
    simp only [rowScale,winningScale,normalizedRadius_winner hk,one_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hn) (Nat.sub_le_sub_right e 1)) (Real.exp_pos _).le
  · let r := normalizedRadius v k
    let R := Rigidity.cumulativeRadius v
    let m := (rowContacts v k).card-1
    have hr : 0 ≤ r := div_nonneg
      ((norm_nonneg _).trans ((certificate v k).encloses 0))
      (mul_nonneg (by norm_num) (volume_pos v hv).le)
    have hR : r < R := nonwinner_radius_lt v hv k hk
    have hgap : r^2 < R^2 := by
      have : 0 < (R-r)*(R+r) := mul_pos (sub_pos.mpr hR) (by linarith)
      nlinarith only [this]
    let K := (m.factorial : ℝ)/(R^2-r^2)^m
    have hK : 0 < K := div_pos (by positivity) (pow_pos (sub_pos.mpr hgap) _)
    refine ⟨K,hK,?_⟩
    intro n hn
    have ht : 1 ≤ (Real.sqrt n)^(winningContactCount v-1) := one_le_pow₀ (Real.one_le_sqrt.mpr hn)
    calc
      rowScale v k n ≤ K * Real.exp (n*R^2) := sqrt_power_absorbed hgap hn m
      _ ≤ (K * Real.exp (n*R^2)) * (Real.sqrt n)^(winningContactCount v-1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le (Real.exp_pos _).le)
      _ = K * winningScale v n := by change _ = K * (_ * _); ring

/-- Finite weighted sum of all row scales, with the winning contact exponent. -/
theorem sum_rowScale_upper (v : Face → Point) (hv : AffineIndependent ℝ v)
    (D : Fin 3 → ℝ) (hD : ∀ k, 0 ≤ D k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n →
      (∑ k, D k * n * rowScale v k n) ≤ C * n * winningScale v n := by
  classical
  choose K hK hbd using (fun k => rowScale_le_winningScale v hv k)
  let C := ∑ k, D k * K k
  have hc : 0 ≤ C := Finset.sum_nonneg (fun k _ => mul_nonneg (hD k) (hK k).le)
  refine ⟨C+1, by linarith, ?_⟩
  intro n hn
  have hn0 := zero_le_one.trans hn
  have hs : 0 ≤ winningScale v n :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) _)
  calc
    _ ≤ ∑ k, D k * n * (K k * winningScale v n) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hbd k n hn) (mul_nonneg (hD k) hn0))
    _ = C * n * winningScale v n := by
      simp only [C,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) hn0) hs

/-- Uniform upper bound on all three gap partitions, including the
independent origin. Summation subsets can vary by row and scale; their
only constraint is the exact total gap. -/
theorem physical_partitions_upper (v : Face → Point) (hv : AffineIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (_ : 0 < N) (s : Fin 3 → Finset (Face → Fin (N+1))),
      (∀ k x, x ∈ s k → (∑ i, (x i).val) = N) →
      (∑ k, ∑ _u : Fin N, ∑ x ∈ s k, Real.exp (gapExponent (normalizedPoints v k)
        (fun i => ((x i).val : ℝ)) N)) ≤ C * (N:ℝ) * winningScale v N := by
  classical
  choose D hD hrow using (fun k => row_gap_origin_upper v hv k)
  obtain ⟨C,hC,hsum⟩ := sum_rowScale_upper v hv D (fun k => (hD k).le)
  refine ⟨C,hC,?_⟩
  intro N hN s hs
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  calc
    _ ≤ ∑ k, D k * (N:ℝ) * rowScale v k N := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ _ := hrow k N hN (s k) (hs k)
        _ = _ := by unfold rowScale; ring
    _ ≤ _ := hsum (N:ℝ) hn

/-- Four-contact detection on physical maximizers is precisely the maximal
possible value of the winning contact count. -/
theorem fourOn_iff_winningContactCount_eq_four (v : Face → Point)
    (hv : AffineIndependent ℝ v) : FourOn v ↔ winningContactCount v = 4 := by
  classical
  rw [fourOn_iff_zero_slack v hv]
  have bound : winningContactCount v ≤ 4 :=
    Finset.sup_le (fun k _ => by simpa using (rowContacts v k).card_le_univ)
  constructor
  · rintro ⟨k,hk,ht⟩
    have he : rowContacts v k = Finset.univ := Finset.eq_univ_of_forall (fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht i⟩)
    have h := Finset.le_sup (f := fun j => (rowContacts v j).card) hk
    change (rowContacts v k).card ≤ winningContactCount v at h
    rw [he] at h
    exact le_antisymm bound (by simpa using h)
  · intro he
    obtain ⟨k,hk,hc⟩ := winningContactCount_attained v
    have hu : rowContacts v k = Finset.univ :=
      (rowContacts v k).card_eq_iff_eq_univ.mp (by simpa using hc.trans he)
    refine ⟨k,hk,fun i => ?_⟩
    have hi : i ∈ rowContacts v k := by rw [hu]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2

/-- The origin times the square-root power is the usual half-integer power. -/
theorem winningScale_exponent (v : Face → Point) (hv : AffineIndependent ℝ v)
    {n : ℝ} (hn : 0 < n) :
    n * winningScale v n = Real.exp (n*Rigidity.cumulativeRadius v^2) *
      n^(((winningContactCount v:ℝ)+1)/2) := by
  obtain ⟨k,_,hk⟩ := winningContactCount_attained v
  have hr : 1 ≤ winningContactCount v := by
    rw [← hk]
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr (rowContacts_nonempty v hv k))
  let m := winningContactCount v-1
  have hm : (m:ℝ) = (winningContactCount v:ℝ)-1 := by
    simp only [m,Nat.cast_sub hr,Nat.cast_one]
  have hp : n*(Real.sqrt n)^m = n^(((winningContactCount v:ℝ)+1)/2) := by
    calc
      _ = n^(1:ℝ) * (n^(1/(2:ℝ)))^(m:ℝ) := by rw [Real.rpow_one,Real.rpow_natCast,← Real.sqrt_eq_rpow]
      _ = n^(1 + (1/(2:ℝ))*(m:ℝ)) := by rw [Real.rpow_add hn,Real.rpow_mul hn.le]
      _ = _ := by rw [hm]; congr 1; ring
  change n*(_*(Real.sqrt n)^m) = _
  rw [mul_left_comm,hp]

/-- Exact lower constant left by squaring the diagonal estimate and dividing
by the exponentially normalized overlap estimate. -/
theorem diagonal_ratio (A b : ℝ) :
    (Real.exp (A-b))^2 / Real.exp A = Real.exp A * Real.exp (-2*b) := by
  apply (div_eq_iff (Real.exp_ne_zero _)).mpr
  rw [pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

/-- A finite initial scale range is absorbed using the positive
ratios. -/
theorem lower_extend_finite (M T : ℕ → ℝ) (N₀ : ℕ) {c : ℝ} (hc : 0 < c)
    (hsmall : ∀ n, 0 < n → n < N₀ → 0 < M n ∧ 0 < T n)
    (hlarge : ∀ n, N₀ ≤ n → c*T n ≤ M n)
    (ht : ∀ n, N₀ ≤ n → 0 ≤ T n) :
    ∃ d : ℝ, 0 < d ∧ ∀ n, 0 < n → d*T n ≤ M n := by
  classical
  let s := (Finset.range N₀).filter (fun n => 0 < n)
  let A := insert c (s.image (fun n => M n / T n))
  have ha : A.Nonempty := ⟨c,Finset.mem_insert_self ..⟩
  let d := A.min' ha
  have hd : 0 < d := by
    change 0 < A.min' ha
    rcases Finset.mem_insert.mp (A.min'_mem ha) with he | he
    · rwa [he]
    · obtain ⟨n,hn,he⟩ := Finset.mem_image.mp he
      have h := hsmall n (Finset.mem_filter.mp hn).2
        (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
      rw [← he]
      exact div_pos h.1 h.2
  refine ⟨d,hd,?_⟩
  intro n hn
  by_cases h : n < N₀
  · have hs : n ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hn⟩
    have hd' : d ≤ M n / T n := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs) : M n / T n ∈ A)
    exact (le_div_iff₀ (hsmall n hn h).2).mp hd'
  · have hge := Nat.le_of_not_gt h
    have hd' : d ≤ c := Finset.min'_le _ _ (Finset.mem_insert_self ..)
    exact (mul_le_mul_of_nonneg_right hd' (ht n hge)).trans (hlarge n hge)

end HearingTetrahedra.ContactRate
