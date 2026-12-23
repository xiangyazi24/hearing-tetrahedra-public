import HearingTetrahedra.ContactRate.Counting
import HearingTetrahedra.ContactRate.GridGaussian

/-! # The maximum of the finite-grid Gaussian tilts -/
noncomputable section
open scoped BigOperators NNReal
open MeasureTheory
namespace HearingTetrahedra.ContactRate
open GridGaussian

/-- Coefficient vector of the bridge statistic on four integer contact times. -/
def gridCoeff {N : ℕ} (w : Fin 4 → Fin 3 → ℝ) (t : Fin 4 → Fin N) : Fin N × Fin 3 → ℝ :=
  center (step w (fun i => (t i).val))

/-- Nonnegative finite maximum; its value on the empty set is zero. -/
def peak {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : Finset κ) (x : ι → ℝ) : ℝ :=
  ((s.sup fun k => (tilt (A k) x).toNNReal) : ℝ≥0)

/-- Inserting one schedule takes a pointwise maximum. -/
theorem peak_insert {ι κ : Type*} [Fintype ι] [DecidableEq κ] (A : κ → ι → ℝ)
    (s : Finset κ) (k : κ) (x : ι → ℝ) :
    peak A (insert k s) x = max (tilt (A k) x) (peak A s x) := by
  unfold peak
  rw [Finset.sup_insert]
  refine (NNReal.coe_max _ _).trans ?_
  rw [Real.coe_toNNReal (tilt (A k) x) (Real.exp_pos _).le]

/-- A finite maximum is integrable under the product Gaussian law. -/
theorem peak_integrable {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : Finset κ) :
    Integrable (peak A s) (law ι) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : peak A ∅ = fun _ => 0 := by
      funext x
      simp [peak]
    rw [h]
    exact integrable_zero _ _ _
  | @insert k s hk ih =>
    have h : peak A (insert k s) = (tilt (A k)) ⊔ (peak A s) := by
      funext x
      exact peak_insert A s k x
    rw [h]
    exact (tilt_integrable (A k)).sup ih

/-- Each selected tilt is bounded by the finite maximum. -/
theorem tilt_le_peak {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : Finset κ)
    {k : κ} (hk : k ∈ s) (x : ι → ℝ) : tilt (A k) x ≤ peak A s x := by
  have h := Finset.le_sup (f := fun k => (tilt (A k) x).toNNReal) hk
  calc
    _ = ↑((tilt (A k) x).toNNReal) := (Real.coe_toNNReal _ (Real.exp_pos _).le).symm
    _ ≤ _ := h

/-- Upper bound by the sum of one-schedule moments, with no independence assumption. -/
theorem peak_upper {ι κ : Type*} [Fintype ι] (A : κ → ι → ℝ) (s : Finset κ) :
    (∫ x, peak A s x ∂law ι) ≤ ∑ k ∈ s, Real.exp (energy (A k)) := by
  classical
  have h (x : ι → ℝ) : peak A s x ≤ ∑ k ∈ s, tilt (A k) x := by
    induction s using Finset.induction_on with
    | empty => simp [peak]
    | @insert k s hk ih =>
      rw [peak_insert, Finset.sum_insert hk]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le))
        (ih.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  calc
    _ ≤ ∫ x, (∑ k ∈ s, tilt (A k) x) ∂law ι := integral_mono (peak_integrable A s)
      (integrable_finsetSum s fun k _ => tilt_integrable (A k)) h
    _ = _ := by rw [integral_finsetSum s (fun k _ => tilt_integrable (A k))]; simp only [tilt_moment]

/-- Moment of the mesh-one bridge circle of integer length `N`, not of the continuous supremum. -/
def gridMoment (N : ℕ) (w : Fin 4 → Fin 3 → ℝ) : ℝ :=
  ∫ x, peak (gridCoeff (N := N) w) Finset.univ x ∂law (Fin N × Fin 3)

/-- Sum of coordinate distances in the fixed unwrapped chart. -/
def chartDistance {N : ℕ} (t u : Fin 4 → Fin N) : ℝ :=
  ∑ j, (natSep (u j).val (t j).val : ℝ)

/-- The four-dimensional exponentially decaying overlap kernel has a row
price independent of the circumference and the selected schedules. -/
theorem overlap_row {N : ℕ} (s : Finset (Fin 4 → Fin N)) (t : Fin 4 → Fin N)
    {c : ℝ} (hc : 0 < c) :
    (∑ u ∈ s, Real.exp ((-c/4)*chartDistance t u)) ≤
      (2/(1-Real.exp (-c/4)))^4 := by
  classical
  let q := Real.exp (-c/4)
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B : ℝ := 2/(1-q)
  let lane : Fin 4 → Fin N → ℝ := fun j a => q^(natSep a.val (t j).val)
  have cols (j : Fin 4) : ∑ i, lane j i ≤ B := by
    change (∑ i : Fin N, q^(natSep i.val (t j).val)) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun a => q^(natSep a (t j).val))]
    exact centered_geometric_subsum (Finset.range N) (t j).val q0 q1
  have cap (u : Fin 4 → Fin N) : Real.exp ((-c/4)*chartDistance t u) = ∏ j, lane j (u j) := by
    unfold chartDistance
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by
      rw [mul_comm, Real.exp_nat_mul]
  have z := sum_le_product_of_lane_bounds s
    (fun u => Real.exp ((-c/4)*chartDistance t u)) lane (fun _ => B)
    (fun j i => pow_nonneg q0 _) (fun u _ => (cap u).le) cols
  simpa [B,q,div_pow] using z

/-- The finite Gaussian maximum gains the cardinality of a family of
well-separated, high-energy schedules. -/
theorem gridMoment_lower {N : ℕ} (w : Fin 4 → Fin 3 → ℝ) (s : Finset (Fin 4 → Fin N))
    (A b c : ℝ) (hc : 0 < c)
    (lower : ∀ t ∈ s, A-b ≤ energy (gridCoeff w t))
    (upper : ∀ t ∈ s, energy (gridCoeff w t) ≤ A)
    (sep : ∀ t ∈ s, ∀ u ∈ s, c*chartDistance t u ≤
      energy (fun j => gridCoeff w t j - gridCoeff w u j)) :
    (s.card:ℝ) * (Real.exp (A-b))^2 /
      (Real.exp A * (2/(1-Real.exp (-c/4)))^4) ≤ gridMoment N w := by
  classical
  let a := gridCoeff (N := N) w
  let mass := fun t => Real.exp (energy (a t))
  let ov := fun t u => Real.exp ((energy (a t)+energy (a u))/2 -
    energy (fun j => a t j - a u j)/4)
  let f := fun t x => Real.sqrt (tilt (a t) x)
  let M := peak a Finset.univ
  have Ms (x) : (Real.sqrt (M x))^2 = M x := Real.sq_sqrt (show 0 ≤ M x from NNReal.coe_nonneg _)
  have diagI (t) : (∫ x, f t x * f t x ∂law (Fin N × Fin 3)) = mass t := by
    change (∫ x, Real.sqrt (tilt (a t) x) * Real.sqrt (tilt (a t) x) ∂_) = _
    have hs (x) : Real.sqrt (tilt (a t) x) * Real.sqrt (tilt (a t) x) = tilt (a t) x :=
      Real.mul_self_sqrt (Real.exp_pos _).le
    simp_rw [hs]
    exact tilt_moment _
  have pairI (t u) : (∫ x, f t x * f u x ∂law (Fin N × Fin 3)) = ov t u := sqrt_overlap _ _
  have q1 : Real.exp (-c/4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have steps (t) (ht : t ∈ s) : (∑ u ∈ s, ov t u) ≤ Real.exp A*(2/(1-Real.exp (-c/4)))^4 := by
    calc
      _ ≤ ∑ u ∈ s, Real.exp A * Real.exp ((-c/4)*chartDistance t u) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [a]; nlinarith only [upper t ht,upper u hu,sep t ht u hu])
      _ = Real.exp A * (∑ u ∈ s, Real.exp ((-c/4)*chartDistance t u)) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (overlap_row s t hc) (Real.exp_pos _).le
  apply cardinal_gain s mass ov _ _ _ (Real.exp_pos _).le (by positivity)
    (fun t ht => Real.exp_le_exp.mpr (lower t ht)) steps
  intro z hz
  have H := integral_max_minorant (law (Fin N × Fin 3)) s f (fun x => Real.sqrt (M x)) z hz
    (fun _ _ _ => Real.sqrt_nonneg _) (fun x t _ => Real.sqrt_le_sqrt (tilt_le_peak a _ (Finset.mem_univ t) x))
    (by simpa only [Ms] using (peak_integrable a Finset.univ))
    (fun t _ u _ => sqrt_overlap_integrable (a t) (a u))
  simp only [diagI,pairI,Ms] at H
  exact H

/-- A common zero stretch prevents centering from removing the schedule's energy.
The estimate holds for every candidate mean, not only the arithmetic mean. -/
theorem zeroStretch_energy {N d : ℕ} (Y : Fin N → Fin d → ℝ) (μ : Fin d → ℝ)
    (Z : Finset (Fin N)) {η : ℝ} (hη : 0 < η)
    (hsize : η * (N : ℝ) ≤ (Z.card : ℝ))
    (hzero : ∀ s ∈ Z, ∀ j, Y s j = 0) :
    η * (∑ s, ∑ j, (Y s j)^2) ≤
      (2*η+2) * (∑ s, ∑ j, (Y s j-μ j)^2) := by
  classical
  let E : ℝ := ∑ s, ∑ j, (Y s j-μ j)^2
  let B : ℝ := ∑ j, (μ j)^2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ : (Z.card : ℝ)*B ≤ E := by
    calc
      (Z.card : ℝ)*B = ∑ _s ∈ Z, B := by simp [nsmul_eq_mul]
      _ = ∑ s ∈ Z, ∑ j, (Y s j-μ j)^2 := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [B, hzero s hs]
      _ ≤ E := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hraw : (∑ s, ∑ j, (Y s j)^2) ≤ 2*E + 2*(N : ℝ)*B := by
    calc
      (∑ s, ∑ j, (Y s j)^2) ≤ ∑ s, ∑ j, (2*(Y s j-μ j)^2+2*(μ j)^2) := by
        exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (Y s j-2*μ j)]
      _ = 2*E + 2*(N : ℝ)*B := by
        dsimp [E,B]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hpaid := (mul_le_mul_of_nonneg_right hsize hB).trans hZ
  change η * (∑ s, ∑ j, (Y s j)^2) ≤ (2*η+2)*E
  nlinarith only [mul_le_mul_of_nonneg_left hraw hη.le, hpaid]

/-- Mesh rows on which a single labelled tail cutoff changes. -/
def differingRows {N : ℕ} (a b : Fin N) : Finset (Fin N) :=
  Finset.Ico (min a b) (max a b)

/-- Endpoint multiplicity is its integer distance, including ties at zero. -/
theorem differingRows_card {N : ℕ} (a b : Fin N) :
    (differingRows a b).card = natSep a.val b.val := by
  rcases le_total a b with h | h
  · rw [differingRows, min_eq_left h, max_eq_right h, Fin.card_Ico]
    simp [natSep, Nat.sub_eq_zero_of_le (show a.val ≤ b.val from h)]
  · rw [differingRows, min_eq_right h, max_eq_left h, Fin.card_Ico]
    simp [natSep, Nat.sub_eq_zero_of_le (show b.val ≤ a.val from h)]

/-- If each mismatch row has raw energy at least κ, its cost can be charged to
at most four labels. Summing over all rows gives the full endpoint distance. -/
theorem mismatch_charge {N d : ℕ} (t u : Fin 4 → Fin N)
    (Y : Fin N → Fin d → ℝ) {κ : ℝ}
    (hpay : ∀ i j, j ∈ differingRows (t i) (u i) → κ ≤ ∑ z, (Y j z)^2) :
    κ * (∑ i, (natSep (t i).val (u i).val : ℝ)) ≤
      4 * ∑ j, ∑ z, (Y j z)^2 := by
  classical
  have hsingle (i : Fin 4) : κ * (natSep (t i).val (u i).val : ℝ) ≤
       ∑ j, ∑ z, (Y j z)^2 := by
    let L := differingRows (t i) (u i)
    have hc : (L.card : ℝ) = (natSep (t i).val (u i).val : ℝ) := by exact_mod_cast differingRows_card (t i) (u i)
    calc
      κ * (natSep (t i).val (u i).val : ℝ) = ∑ _j ∈ L, κ := by simp [nsmul_eq_mul,hc,mul_comm]
      _ ≤ ∑ j ∈ L, ∑ z, (Y j z)^2 := Finset.sum_le_sum (fun j hj => hpay i j hj)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = ∑ i, κ * (natSep (t i).val (u i).val : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin 4, (∑ j, ∑ z, (Y j z)^2) := Finset.sum_le_sum fun i _ => hsingle i
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform centered schedule separation, from common-zero rows and a local
proper-subset cost, before specializing the mean or the four physical faces. -/
theorem mesh_centered_separation {N d : ℕ} (t u : Fin 4 → Fin N)
    (Y : Fin N → Fin d → ℝ) (μ : Fin d → ℝ) (Z : Finset (Fin N))
    {η κ : ℝ} (hη : 0 < η) (hZ : η * (N : ℝ) ≤ (Z.card : ℝ))
    (h0 : ∀ s ∈ Z, ∀ j, Y s j = 0)
    (hpay : ∀ i j, j ∈ differingRows (t i) (u i) → κ ≤ ∑ z, (Y j z)^2) :
    (η * κ / (8 * (1+η))) * (∑ i, (natSep (t i).val (u i).val : ℝ)) ≤
      ∑ s, ∑ j, (Y s j - μ j)^2 := by
  have hm := mul_le_mul_of_nonneg_left (mismatch_charge t u Y hpay) hη.le
  have hz := zeroStretch_energy Y μ Z hη hZ h0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hm,hz]

/-- Labels still present in the step function at a mesh point. -/
def tailMask {N : ℕ} (t : Fin 4 → Fin N) (j : Fin N) : Finset (Fin 4) :=
  Finset.univ.filter fun i => j < t i

@[simp] theorem mem_tailMask {N : ℕ} (t : Fin 4 → Fin N) (j : Fin N) (i : Fin 4) :
    i ∈ tailMask t j ↔ j < t i := by simp [tailMask]

/-- Two schedules in a common order have nested tails at each mesh point. -/
theorem tailMask_nested {N : ℕ} (t u : Fin 4 → Fin N)
    (ord : ∀ a b, t a < t b → u a ≤ u b) (j : Fin N) :
    tailMask t j ⊆ tailMask u j ∨ tailMask u j ⊆ tailMask t j := by
  classical
  by_cases ht : tailMask t j ⊆ tailMask u j
  · exact Or.inl ht
  right
  by_contra hu
  obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp ht
  obtain ⟨b, hb, hnb⟩ := Finset.not_subset.mp hu
  simp only [mem_tailMask, not_lt] at ha hna hb hnb
  exact (not_lt_of_ge (ord b a (lt_of_le_of_lt hnb ha))) (lt_of_le_of_lt hna hb)

/-- No difference of two masks is the complete set of labels when the two
ranges of jump times overlap in the corresponding direction. -/
theorem tailMask_sdiff_proper {N : ℕ} (t u : Fin 4 → Fin N)
    (spans : ∃ a b, t a ≤ u b) (j : Fin N) :
    tailMask t j \ tailMask u j ≠ Finset.univ := by
  rintro he
  obtain ⟨a,b,hab⟩ := spans
  have ha : a ∈ tailMask t j \ tailMask u j := by rw [he]; exact Finset.mem_univ _
  have hb : b ∈ tailMask t j \ tailMask u j := by rw [he]; exact Finset.mem_univ _
  exact (Finset.mem_sdiff.mp hb).2 ((mem_tailMask u j b).2
    (lt_of_lt_of_le ((mem_tailMask t j a).1 (Finset.mem_sdiff.mp ha).1) hab))

/-- Exact squared separation charged to a single different label. Only
nonempty proper sums of physical face vectors have to be bounded below. -/
theorem properSubset_mismatch {N d : ℕ} (w : Fin 4 → Fin d → ℝ)
    (t u : Fin 4 → Fin N) {κ : ℝ}
    (cost : ∀ D : Finset (Fin 4), D.Nonempty → D ≠ Finset.univ → κ ≤ ∑ z, (∑ a ∈ D, w a z)^2)
    (ord : ∀ a b, t a < t b → u a ≤ u b)
    (htu : ∃ a b, t a ≤ u b) (hut : ∃ a b, u a ≤ t b)
    {i : Fin 4} {j : Fin N} (hj : j ∈ differingRows (t i) (u i)) :
    κ ≤ ∑ z, ((∑ a ∈ tailMask t j, w a z) - (∑ a ∈ tailMask u j, w a z))^2 := by
  classical
  have hne : tailMask t j ≠ tailMask u j := by
    intro he
    have hi : (j < t i) ↔ (j < u i) := by rw [← mem_tailMask t j i, he, mem_tailMask]
    rcases le_total (t i) (u i) with h|h
    · simp only [differingRows,min_eq_left h,max_eq_right h,Finset.mem_Ico] at hj
      exact (not_lt_of_ge hj.1) (hi.mpr hj.2)
    · simp only [differingRows,min_eq_right h,max_eq_left h,Finset.mem_Ico] at hj
      exact (not_lt_of_ge hj.1) (hi.mp hj.2)
  have side (A B : Finset (Fin 4)) (sub : B ⊆ A) (ne : A ≠ B)
      (proper : A \ B ≠ Finset.univ) :
      κ ≤ ∑ z, ((∑ a ∈ A,w a z) - (∑ a ∈ B,w a z))^2 := by
    have nn : ¬ A ⊆ B := fun h => ne (Finset.Subset.antisymm h sub)
    obtain ⟨a,ha,hb⟩ := Finset.not_subset.mp nn
    have h := cost (A \ B) ⟨a, Finset.mem_sdiff.mpr ⟨ha,hb⟩⟩ proper
    simpa only [Finset.sum_sdiff_eq_sub sub] using h
  rcases tailMask_nested t u ord j with h|h
  · have h' := side _ _ h (Ne.symm hne) (tailMask_sdiff_proper u t hut j)
    calc
      κ ≤ ∑ z, ((∑ a ∈ tailMask u j, w a z)-(∑ a ∈ tailMask t j, w a z))^2 := h'
      _ = _ := Finset.sum_congr rfl (fun z _ => by ring)
  · exact side _ _ h hne (tailMask_sdiff_proper t u htu j)

end HearingTetrahedra.ContactRate
