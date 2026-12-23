import HearingTetrahedra.ContactRate.Definitions
import HearingTetrahedra.ContactRate.ContactGeometry

/-! # Physical ordered-grid separation and schedule realization -/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace HearingTetrahedra.ContactRate

open GridGaussian

/-- On a synchronized ordered chart, the centered physical coefficient vectors
separate by the sum of the integer endpoint displacements. -/
theorem gridCoeff_separation {N : ℕ} (w : Fin 4 → Fin 3 → ℝ)
    (t u : Fin 4 → Fin N) (Z : Finset (Fin N)) {κ η : ℝ} (hη : 0 < η)
    (hZ : η * (N : ℝ) ≤ (Z.card : ℝ))
    (right : ∀ j ∈ Z, ∀ i, t i ≤ j ∧ u i ≤ j)
    (cost : ∀ D : Finset (Fin 4), D.Nonempty → D ≠ Finset.univ → κ ≤ ∑ z, (∑ a ∈ D, w a z)^2)
    (ord : ∀ a b, t a < t b → u a ≤ u b)
    (htu : ∃ a b, t a ≤ u b) (hut : ∃ a b, u a ≤ t b) :
    (η*κ/(8*(1+η))) * (∑ i, (natSep (t i).val (u i).val : ℝ)) ≤
      energy (fun k => gridCoeff w t k - gridCoeff w u k) := by
  classical
  let raw (q : Fin 4 → Fin N) (j : Fin N) (z : Fin 3) := ∑ a ∈ tailMask q j, w a z
  let A (q : Fin 4 → Fin N) : Fin N × Fin 3 → ℝ := step w (fun i => (q i).val)
  let Y (j : Fin N) (z : Fin 3) := raw t j z - raw u j z
  let μ (z : Fin 3) := GridGaussian.mean (A t) z - GridGaussian.mean (A u) z
  have hr (q : Fin 4 → Fin N) (j : Fin N) (z : Fin 3) : raw q j z = A q (j,z) := by
    simp only [raw, tailMask, Finset.sum_filter, A, step]; rfl
  have emptyMask (q : Fin 4 → Fin N) (j : Fin N) (H : ∀ i, q i ≤ j) :
      tailMask q j = ∅ := by
    ext i
    simp [not_lt_of_ge (H i)]
  have zero : ∀ j ∈ Z, ∀ z, Y j z = 0 := by
    intro j hj z
    simp [Y,raw,emptyMask t j (fun i => (right j hj i).1),emptyMask u j (fun i => (right j hj i).2)]
  have paid : ∀ i j, j ∈ differingRows (t i) (u i) → κ ≤ ∑ z, (Y j z)^2 :=
    fun _ _ h => properSubset_mismatch w t u cost ord htu hut h
  apply (mesh_centered_separation t u Y μ Z hη hZ zero paid).trans_eq
  unfold energy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro z _
  simp only [Y,μ,hr,gridCoeff,center,A]; ring

/-- Insert only the enumerated contact gaps into the three linear gaps. -/
def laneGap {ι : Type*} [Fintype ι] (lane : ι ↪ Fin 3) (g : ι → ℕ) (i : Fin 3) : ℕ :=
  ∑ a, if lane a = i then g a else 0

/-- No gap is lost when the free coordinates are laid into their slots. -/
theorem laneGap_sum {ι : Type*} [Fintype ι] (lane : ι ↪ Fin 3) (g : ι → ℕ) :
    (∑ i, laneGap lane g i) = ∑ a, g a := by
  classical
  unfold laneGap
  rw [Finset.sum_comm]
  simp

@[simp] theorem laneGap_at {ι : Type*} [Fintype ι] (lane : ι ↪ Fin 3)
    (g : ι → ℕ) (a : ι) : laneGap lane g (lane a) = g a := by
  classical
  simp [laneGap,lane.injective.eq_iff]

/-- Sorted absolute jump times, allowing ties exactly when gaps vanish. -/
def stamps (o : ℕ) (g : Fin 3 → ℕ) : Fin 4 → ℕ :=
  ![o, o+g 0, o+g 0+g 1, o+g 0+g 1+g 2]

/-- The sorted representation is monotone even when two labels are simultaneous. -/
theorem stamps_mono (o : ℕ) (g : Fin 3 → ℕ) : Monotone (stamps o g) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [stamps] <;> omega

@[simp] theorem stamps_last (o : ℕ) (g : Fin 3 → ℕ) : stamps o g 3 = o + ∑ i, g i := by
  simp [stamps,Fin.sum_univ_succ,Nat.add_assoc]

/-- Reading the first mark and successive differences recovers every input. -/
theorem stamps_injective {o o' : ℕ} {g h : Fin 3 → ℕ} (he : stamps o g = stamps o' h) :
    o = o' ∧ g = h := by
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  have e3 := congrFun he 3
  change o = o' at e0
  change o+g 0 = o'+h 0 at e1
  change o+g 0+g 1 = o'+h 0+h 1 at e2
  change o+g 0+g 1+g 2 = o'+h 0+h 1+h 2 at e3
  have g0 : g 0 = h 0 := by omega
  have g1 : g 1 = h 1 := by omega
  have g2 : g 2 = h 2 := by omega
  exact ⟨e0, funext fun | 0 => g0 | 1 => g1 | 2 => g2⟩

/-- Parameters of a finite unwrapped integer box. The two capacity inequalities
are explicit arithmetic checks on N and the rounded centers, not conclusions
concerning the grid moment. -/
structure ChartBox (ι : Type*) [Fintype ι] (N : ℕ) where
  origins : ℕ
  width : ℕ
  tail : ℕ
  tail_pos : 0 < tail
  lane : ι ↪ Fin 3
  posOf : Equiv.Perm (Fin 4)
  base : ι → ℕ
  capacity : origins + (∑ a, base a) + Fintype.card ι * (2*width) + tail ≤ N
  interlace : origins ≤ ∑ a, base a

abbrev ChartBox.Index {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) :=
  Fin B.origins × (ι → Fin B.width)

/-- The three inter-jump gaps, including identically zero gaps. -/
def ChartBox.gaps {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) (x : B.Index) : Fin 3 → ℕ :=
  laneGap B.lane (freeGap B.base B.width x.2)

/-- Every represented interval ends before the common terminal tail. -/
theorem ChartBox.before_tail {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) (i : Fin 4) : stamps x.1.val (B.gaps x) i + B.tail ≤ N := by
  have last := (gapCode_room N B.origins B.width B.tail B.base B.capacity x).1
  have hi := stamps_mono x.1.val (B.gaps x) (show i ≤ (3 : Fin 4) by omega)
  rw [stamps_last] at hi
  have hsum : (∑ k, B.gaps x k) = ∑ a, freeGap B.base B.width x.2 a := laneGap_sum ..
  rw [hsum] at hi
  omega

/-- A schedule of four labelled times, not a tuple of gaps. -/
def ChartBox.time {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) (i : Fin 4) : Fin N :=
  ⟨stamps x.1.val (B.gaps x) (B.posOf i), by have := B.before_tail x (B.posOf i); have := B.tail_pos; omega⟩

/-- Different origin-and-gap choices cannot coincide as labelled schedules. -/
theorem ChartBox.time_injective {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) :
    Function.Injective B.time := by
  intro x y he
  have hh : stamps x.1.val (B.gaps x) = stamps y.1.val (B.gaps y) := by
    funext i
    have hh := congrArg Fin.val (congrFun he (B.posOf.symm i))
    simpa only [ChartBox.time,Equiv.apply_symm_apply] using hh
  obtain ⟨ho,hg⟩ := stamps_injective hh
  apply Prod.ext
  · exact Fin.ext ho
  · funext a
    apply Fin.ext
    have hd := congrFun hg (B.lane a)
    simp only [ChartBox.gaps,laneGap_at,freeGap] at hd
    omega

/-- The labelled schedules have exactly the advertised multiplicity. -/
theorem ChartBox.time_card {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (B : ChartBox ι N) :
    (Finset.univ.image B.time).card = B.origins * B.width ^ Fintype.card ι := by
  classical
  rw [Finset.card_image_of_injective _ B.time_injective]
  simp [ChartBox.Index]

/-- The order of labels can have ties but never opposite strict orders. -/
theorem ChartBox.sameOrder {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x y : B.Index) {a b : Fin 4} (h : B.time x a < B.time x b) : B.time y a ≤ B.time y b := by
  have h' : B.posOf a < B.posOf b := by
    by_contra hn
    have hh := stamps_mono x.1.val (B.gaps x) (le_of_not_gt hn)
    exact (not_lt_of_ge hh) h
  exact stamps_mono y.1.val (B.gaps y) h'.le

/-- Every possible first jump precedes every possible last jump. -/
theorem ChartBox.spans {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) (x y : B.Index) :
    ∃ a b, B.time x a ≤ B.time y b := by
  refine ⟨B.posOf.symm 0,B.posOf.symm 3,?_⟩
  change stamps x.1.val (B.gaps x) (B.posOf (B.posOf.symm 0)) ≤
    stamps y.1.val (B.gaps y) (B.posOf (B.posOf.symm 3))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,stamps_last]
  change x.1.val ≤ y.1.val + ∑ i, B.gaps y i
  have hsum : (∑ k, B.gaps y k) = ∑ a, freeGap B.base B.width y.2 a := laneGap_sum ..
  rw [hsum]
  have hh : (∑ a, B.base a) ≤ ∑ a, freeGap B.base B.width y.2 a :=
    Finset.sum_le_sum fun a _ => by simp only [freeGap]; omega
  have := B.interlace; have := x.1.isLt
  omega

/-- The same final non-wrapping interval is empty of jumps for every point of
the box, not a different interval for each pair of schedules. -/
def ChartBox.tailRows {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) : Finset (Fin N) :=
  Finset.Ici ⟨N-B.tail, by have := B.tail_pos; have := B.capacity; omega⟩

theorem ChartBox.tailRows_card {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N) :
    B.tailRows.card = B.tail := by
  rw [ChartBox.tailRows,Fin.card_Ici]
  change N - (N - B.tail) = B.tail
  have := B.capacity; omega

theorem ChartBox.tailRows_after {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) {j : Fin N} (hj : j ∈ B.tailRows) (i : Fin 4) : B.time x i ≤ j := by
  have hj' := Finset.mem_Ici.mp (show j ∈ Finset.Ici (⟨N-B.tail, by have := B.tail_pos; have := B.capacity; omega⟩ : Fin N) from hj)
  change N-B.tail ≤ j.val at hj'
  change stamps x.1.val (B.gaps x) (B.posOf i) ≤ j.val
  have := B.before_tail x (B.posOf i)
  omega

/-- The real lower integral bound can be applied to this exact box. -/
theorem ChartBox.separation {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (w : Fin 4 → Fin 3 → ℝ) {η κ : ℝ} (hη : 0 < η) (hZ : η*(N:ℝ) ≤ (B.tail:ℝ))
    (cost : ∀ D : Finset (Fin 4), D.Nonempty → D ≠ Finset.univ → κ ≤ ∑ z, (∑ a ∈ D, w a z)^2)
    (x y : B.Index) : (η*κ/(8*(1+η)))*chartDistance (B.time x) (B.time y) ≤
      energy (fun k => gridCoeff w (B.time x) k-gridCoeff w (B.time y) k) := by
  have hz : η*(N:ℝ) ≤ (B.tailRows.card:ℝ) := by rw [B.tailRows_card]; exact hZ
  have sep := gridCoeff_separation w (B.time x) (B.time y) B.tailRows hη hz
    (fun j hj i => ⟨B.tailRows_after x hj i,B.tailRows_after y hj i⟩) cost
    (fun _ _ h => B.sameOrder x y h) (B.spans x y) (B.spans y x)
  have symm (a b : ℕ) : natSep a b = natSep b a := by simp [natSep,Nat.add_comm]
  have hd : chartDistance (B.time x) (B.time y) = ∑ i, (natSep (B.time x i).val (B.time y i).val : ℝ) :=
    Finset.sum_congr rfl (fun i _ => by rw [symm (B.time y i).val (B.time x i).val])
  rw [hd]
  exact sep

/-- Fixed-mesh lower-box parameters, obtained by rounding the given maximizing
center's free weights. Only elementary size guards on N enter this construction. -/
def roundedChart {ι : Type*} [Fintype ι] (N : ℕ) (δ : ℝ) (ω : ι → ℝ)
    (lane : ι ↪ Fin 3) (π : Equiv.Perm (Fin 4)) (hδ : 0 < δ)
    (hω : ∀ i, 0 ≤ ω i) (hslack : (∑ i,ω i)+3*δ ≤ 1) (hspan : 2*δ ≤ ∑ i,ω i)
    (hN : 2 ≤ δ*(N:ℝ)) (hk : (Fintype.card ι : ℝ) ≤ δ*(N:ℝ))
    (hsqrt : 2*(Fintype.card ι : ℝ)*Real.sqrt (N:ℝ) ≤ δ*(N:ℝ)) : ChartBox ι N := by
  classical
  let U : ℕ := ⌊δ*(N:ℝ)⌋₊
  let H : ℕ := ⌊Real.sqrt (N:ℝ)⌋₊
  let base (i : ι) : ℕ := ⌊(N:ℝ)*ω i⌋₊
  have hU : (U:ℝ) ≤ δ*(N:ℝ) := Nat.floor_le (by positivity)
  have hU' : δ*(N:ℝ) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have hH : (H:ℝ) ≤ Real.sqrt (N:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hupper : (∑ i, (base i:ℝ)) ≤ (N:ℝ)*(∑ i,ω i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hω i))
  have hlower : (N:ℝ)*(∑ i,ω i) ≤ (∑ i,(base i:ℝ))+(Fintype.card ι:ℝ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, ((base i:ℝ)+1) := Finset.sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
      _ = _ := by simp [Finset.sum_add_distrib]
  have caps : (U:ℝ)+(∑ i,(base i:ℝ))+(Fintype.card ι:ℝ)*(2*(H:ℝ))+U ≤ N := by
    have hscaled := mul_le_mul_of_nonneg_left hslack (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
    have hcount := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*(Fintype.card ι:ℝ) by positivity)
    nlinarith only [hscaled,hcount,hsqrt,hU,hupper]
  have ints : (U:ℝ) ≤ ∑ i,(base i:ℝ) := by
    have hscaled := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
    nlinarith only [hscaled,hU,hk,hlower]
  have pos : 0 < U := by
    have : (0:ℝ) < U := by linarith
    exact_mod_cast this
  exact ⟨U, H, U, pos, lane, π, base, by exact_mod_cast caps, by exact_mod_cast ints⟩

/-- The floor of a scale at least two retains at least half that scale. -/
theorem half_le_floor {x : ℝ} (h : 2 ≤ x) : x/2 ≤ (⌊x⌋₊ : ℝ) := by
  have hh := Nat.lt_floor_add_one x
  linarith

/-- Exact polynomial lower multiplicity on integer scales. -/
theorem rounded_card_lower {N k : ℕ} {δ : ℝ} (hN : 2 ≤ δ*(N:ℝ))
    (hroot : 2 ≤ Real.sqrt (N:ℝ)) :
    ((δ/2)*(N:ℝ))*(Real.sqrt (N:ℝ)/2)^k ≤
      (⌊δ*(N:ℝ)⌋₊ : ℝ)*(⌊Real.sqrt (N:ℝ)⌋₊ : ℝ)^k := by
  have hu : δ/2*(N:ℝ) ≤ (⌊δ*(N:ℝ)⌋₊ : ℝ) := by
    nlinarith only [half_le_floor hN]
  have hh := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (N:ℝ)/2 by positivity)
    (half_le_floor hroot) k
  exact mul_le_mul hu hh (by positivity) (Nat.cast_nonneg _)

open TetraGram in
/-- Error of a rounded contact box costs only a constant in the exponent.
The linear loss vanishes because every nonzero gap lies on the sphere. -/
theorem gapExponent_lower_of_box (p : Fin 4 → Point) (g ω : Fin 4 → ℝ)
    {N R D : ℝ} (hN : 0 < N) (hg : ∑ i,g i = N)
    (contact : ∀ i, g i*(R^2 - ‖p i-HearingTetrahedra.ContactTypes.mean p ω‖^2) = 0)
    (box : ∀ i, |g i-N*ω i| ≤ D*Real.sqrt N) :
    N*R^2 - (D*(∑ i, ‖p i‖))^2 ≤ gapExponent p g N := by
  let A := D*(∑ i, ‖p i‖)
  let v := HearingTetrahedra.ContactTypes.mean p (fun i => g i-N*ω i)
  have hm : ‖v‖ ≤ Real.sqrt N * A := by
    calc
      ‖v‖ ≤ ∑ i, ‖(g i-N*ω i) • p i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (D*Real.sqrt N)*‖p i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (box i) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [A]; ring
  have hsq := pow_le_pow_left₀ (norm_nonneg v) hm 2
  rw [mul_pow,Real.sq_sqrt hN.le] at hsq
  have hdiv : ‖v‖^2/N ≤ A^2 := (div_le_iff₀ hN).mpr (by nlinarith only [hsq])
  rw [gapVariance_eq p g ω (R := R) hN hg]
  simp only [contact,Finset.sum_const_zero,sub_zero]
  change N*R^2 - A^2 ≤ N*R^2 - ‖v‖^2/N
  linarith only [hdiv]

/-- Gap zero is the wrapping pivot. Gaps 1,2,3 follow chronological labels
0,1,2 respectively, exactly as in the physical duration formula. -/
def ChartBox.durations {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) : Fin 4 → ℕ := Fin.cases (N - ∑ i, B.gaps x i) (B.gaps x)

@[simp] theorem ChartBox.durations_sum {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) : (∑ i, B.durations x i) = N := by
  have hr := (gapCode_room N B.origins B.width B.tail B.base B.capacity x).2
  rw [Fin.sum_univ_succ]
  change (N-∑ i,B.gaps x i)+(∑ i,B.gaps x i)=N
  simpa only [ChartBox.gaps,laneGap_sum] using hr

/-- A gap not corresponding to a chosen contact is exactly zero. -/
theorem ChartBox.gaps_zero {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) {j : Fin 3} (h : ∀ a, B.lane a ≠ j) : B.gaps x j = 0 := by
  classical
  simp [ChartBox.gaps,laneGap,h]

/-- The wrapping pivot costs at most the sum of the other three rounding
errors. Contact lanes with zero center weight are included unchanged. -/
theorem ChartBox.duration_error {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) (ω : Fin 4 → ℝ) (hw : ∑ i,ω i = 1)
    (floors : ∀ a, (B.base a : ℝ) ≤ (N:ℝ)*ω (B.lane a).succ ∧
      (N:ℝ)*ω (B.lane a).succ ≤ (B.base a:ℝ)+1)
    (omitted : ∀ j : Fin 3, (∀ a, B.lane a ≠ j) → ω j.succ = 0)
    (hH : (B.width:ℝ) ≤ Real.sqrt (N:ℝ)) (i : Fin 4) :
    |(B.durations x i:ℝ) - (N:ℝ)*ω i| ≤ 6*Real.sqrt (N:ℝ) := by
  classical
  let e (j : Fin 3) : ℝ := (B.gaps x j:ℝ) - (N:ℝ)*ω j.succ
  have he (j : Fin 3) : |e j| ≤ 2*Real.sqrt (N:ℝ) := by
    by_cases hh : ∃ a, B.lane a = j
    · obtain ⟨a,rfl⟩ := hh
      have h := freeGap_error B.base B.width x.2 a ((N:ℝ)*ω (B.lane a).succ) (floors a).1 (floors a).2
      change |(B.gaps x (B.lane a):ℝ)-(N:ℝ)*ω (B.lane a).succ| ≤ _
      rw [ChartBox.gaps,laneGap_at]
      linarith
    · have hn : ∀ a, B.lane a ≠ j := fun a ha => hh ⟨a,ha⟩
      simp [e,B.gaps_zero x hn,omitted j hn,Real.sqrt_nonneg]
  refine Fin.cases ?_ (fun j => ?_) i
  · have dg : (∑ i, (B.durations x i:ℝ)) = (N:ℝ) := by exact_mod_cast B.durations_sum x
    rw [Fin.sum_univ_succ] at hw dg
    have rel : (B.durations x 0:ℝ)-(N:ℝ)*ω 0 = -(∑ j,e j) := by
      have hrest : (∑ j : Fin 3,(B.durations x j.succ:ℝ)) = ∑ j,(B.gaps x j:ℝ) := rfl
      rw [hrest] at dg
      simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum]
      nlinarith only [dg,congrArg (fun y : ℝ => (N:ℝ)*y) hw]
    rw [rel,abs_neg]
    calc
      _ ≤ ∑ j, |e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, 2*Real.sqrt (N:ℝ) := Finset.sum_le_sum fun j _ => he j
      _ = _ := by simp [nsmul_eq_mul]; ring
  · change |e j| ≤ _
    linarith [he j, Real.sqrt_nonneg (N:ℝ)]

open TetraGram in
/-- A box drawn from the sphere contacts loses a uniform bounded amount in its
gap exponent. Only the enumerated lanes and the wrapping pivot require
contact equalities. -/
theorem ChartBox.exponent_lower {ι : Type*} [Fintype ι] {N : ℕ} (B : ChartBox ι N)
    (x : B.Index) (p : Fin 4 → Point) (ω : Fin 4 → ℝ) (R : ℝ)
    (hN : 0 < (N:ℝ)) (hw : ∑ i,ω i = 1)
    (floors : ∀ a, (B.base a : ℝ) ≤ (N:ℝ)*ω (B.lane a).succ ∧
      (N:ℝ)*ω (B.lane a).succ ≤ (B.base a:ℝ)+1)
    (omitted : ∀ j : Fin 3, (∀ a, B.lane a ≠ j) → ω j.succ = 0)
    (hH : (B.width:ℝ) ≤ Real.sqrt (N:ℝ))
    (pivot : R^2 - ‖p 0-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0)
    (active : ∀ a, R^2 - ‖p (B.lane a).succ-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0) :
    (N:ℝ)*R^2 - (6*(∑ i, ‖p i‖))^2 ≤ gapExponent p (fun i => (B.durations x i:ℝ)) (N:ℝ) := by
  classical
  have total : (∑ i, (B.durations x i:ℝ)) = (N:ℝ) := by exact_mod_cast B.durations_sum x
  apply gapExponent_lower_of_box p _ ω hN total
  · refine Fin.cases ?_ (fun j => ?_)
    · simp [pivot]
    · by_cases h : ∃ a, B.lane a = j
      · obtain ⟨a,rfl⟩ := h
        simp [active a]
      · have hn : ∀ a, B.lane a ≠ j := fun a ha => h ⟨a,ha⟩
        simp [ChartBox.durations, B.gaps_zero x hn]
  · exact B.duration_error x ω hw floors omitted hH

open TetraGram in
/-- Lower estimate on the mesh maximum from one synchronized row. The only stochastic
identity requested from the row is the exact log-moment of each step schedule, not the target
bound on a maximum. -/
theorem ChartBox.moment_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (B : ChartBox ι N)
    (w : Fin 4 → Fin 3 → ℝ) (p : Fin 4 → Point) (ω : Fin 4 → ℝ) (R : ℝ)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hZ : η*(N:ℝ) ≤ (B.tail:ℝ))
    (cost : ∀ D : Finset (Fin 4), D.Nonempty → D ≠ Finset.univ → κ ≤ ∑ z, (∑ a ∈ D, w a z)^2)
    (hN : 0 < (N:ℝ)) (hw : ∑ i,ω i = 1) (hH : (B.width:ℝ) ≤ Real.sqrt (N:ℝ))
    (floors : ∀ a, (B.base a : ℝ) ≤ (N:ℝ)*ω (B.lane a).succ ∧
      (N:ℝ)*ω (B.lane a).succ ≤ (B.base a:ℝ)+1)
    (omitted : ∀ j : Fin 3, (∀ a, B.lane a ≠ j) → ω j.succ = 0)
    (inside : ∀ i, 0 ≤ R^2 - ‖p i-HearingTetrahedra.ContactTypes.mean p ω‖^2)
    (pivot : R^2 - ‖p 0-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0)
    (active : ∀ a, R^2 - ‖p (B.lane a).succ-HearingTetrahedra.ContactTypes.mean p ω‖^2 = 0)
    (geometry : ∀ x : B.Index, energy (gridCoeff w (B.time x)) =
      gapExponent p (fun i => (B.durations x i:ℝ)) (N:ℝ)) :
    let c := η*κ/(8*(1+η)); let A := (N:ℝ)*R^2; let b := (6*(∑ i, ‖p i‖))^2
    ((B.origins:ℝ)*(B.width:ℝ)^Fintype.card ι) * (Real.exp (A-b))^2 /
      (Real.exp A*(2/(1-Real.exp (-c/4)))^4) ≤ gridMoment N w := by
  classical
  dsimp only
  have h := gridMoment_lower w (Finset.univ.image B.time) ((N:ℝ)*R^2)
    ((6*(∑ i, ‖p i‖))^2) (η*κ/(8*(1+η))) (by positivity)
  rw [B.time_card,Nat.cast_mul,Nat.cast_pow] at h
  apply h
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    rw [geometry]
    exact B.exponent_lower x p ω R hN hw floors omitted hH pivot active
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    rw [geometry,gapVariance_eq p _ ω (R := R) hN (by exact_mod_cast B.durations_sum x)]
    have hl : 0 ≤ ∑ i, (B.durations x i:ℝ)*(R^2-‖p i-HearingTetrahedra.ContactTypes.mean p ω‖^2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (inside i)
    have hq := div_nonneg (sq_nonneg ‖HearingTetrahedra.ContactTypes.mean p (fun i => (B.durations x i:ℝ)-(N:ℝ)*ω i)‖) hN.le
    exact (sub_le_self _ hq).trans (sub_le_self _ hl)
  · intro t ht u hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
    exact B.separation w hη hZ cost x y

end HearingTetrahedra.ContactRate
