import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import HearingTetrahedra.CrossMoment.OUExitLimit

/-! # A Gaussian path envelope by four-level dyadic chaining

The level j mesh is 16^j = 2^(4*j). We price all child-parent edges,
not just the maximal increment chosen by a path. No edge-independence
assumption is used in the expectation estimate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
namespace HearingTetrahedra.CrossMoment.OUSupMoment

/-- Unnormalized absolute even moment of the unit-variance centered normal. -/
def cNormal (m : ℕ) := ∫ x:ℝ, |x|^(2*m) ∂gaussianReal 0 1

theorem cNormal_nonneg (m : ℕ) : 0 ≤ cNormal m := integral_nonneg fun _ => by positivity

/-- Exact scaling, including degenerate time increments of variance zero. -/
theorem even_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (m : ℕ) :
    (∫ ω, |X ω|^(2*m) ∂P) = (v:ℝ)^m * cNormal m := by
  let c := Real.sqrt (v:ℝ)
  have hsq : c^2 = (v:ℝ) := Real.sq_sqrt v.coe_nonneg
  have he : (⟨c^2,sq_nonneg c⟩ : ℝ≥0) = v := NNReal.eq hsq
  have hs : HasLaw (fun x:ℝ => c*x) (gaussianReal 0 v) (gaussianReal 0 1) := by
    convert gaussianReal_const_mul
      (HasLaw.id : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1)) c using 2
    all_goals first | exact (mul_zero c).symm | exact (mul_zero c) | exact (he.symm.trans (mul_one _).symm) | exact (he.trans (mul_one _).symm) | simp
  let f := fun x:ℝ => |x|^(2*m)
  have hf : AEStronglyMeasurable f (gaussianReal 0 v) := by dsimp [f]; fun_prop
  calc
    _ = ∫ x, f x ∂gaussianReal 0 v := hX.integral_comp hf
    _ = ∫ x:ℝ, f (c*x) ∂gaussianReal 0 1 := (hs.integral_comp hf).symm
    _ = (v:ℝ)^m*cNormal m := by
      simp only [f,abs_mul,mul_pow,
        integral_const_mul, pow_mul, cNormal]
      rw [sq_abs,hsq]

/-- Brownian time in a closed base-16 grid; i is an endpoint index. -/
def clock (T : ℝ≥0) (j i : ℕ) : ℝ≥0 := T*(i:ℝ≥0)/(16:ℝ≥0)^j

/-- Each child is fewer than sixteen new steps away from its parent. -/
theorem edge_variance (T : ℝ≥0) (j i : ℕ) :
    (nndist ((clock T (j+1) i : ℝ≥0):ℝ) ((clock T j (i/16):ℝ≥0):ℝ) : ℝ) ≤
      (T:ℝ)/(16:ℝ)^j := by
  have hnat : 16*(i/16) ≤ i ∧ i ≤ 16*(i/16)+16 := by omega
  have hlo : 16*((i/16:ℕ):ℝ) ≤ (i:ℝ) := by exact_mod_cast hnat.1
  have hhi : (i:ℝ) ≤ 16*((i/16:ℕ):ℝ)+16 := by exact_mod_cast hnat.2
  have hden : 0 < (16:ℝ)^j := by positivity
  have hT := T.coe_nonneg
  rw [coe_nndist,Real.dist_eq]
  simp only [clock,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow]
  norm_num only [NNReal.coe_ofNat]
  rw [pow_succ]
  apply (abs_le).2
  constructor <;> field_simp [ne_of_gt hden] <;>
    nlinarith [mul_nonneg hT (sub_nonneg.mpr hlo),mul_nonneg hT (sub_nonneg.mpr hhi)]

/-- The increment to the preceding parent. -/
def edge {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (j i : ℕ) (ω : Ω) :=
  B (clock T (j+1) i) ω-B (clock T j (i/16)) ω

theorem edge_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (m j i : ℕ) : Integrable (fun ω => |edge B T j i ω|^(2*m)) P := by
  have hLp : MemLp (B (clock T (j+1) i)-B (clock T j (i/16))) ((2*m:ℕ):ℝ≥0∞) P :=
    (hB.hasLaw_sub _ _).hasGaussianLaw.memLp (ENNReal.natCast_ne_top _)
  simpa only [edge,Pi.sub_apply,Real.norm_eq_abs] using hLp.integrable_norm_pow'

theorem edge_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (m j i : ℕ) :
    (∫ ω, |edge B T j i ω|^(2*m) ∂P) ≤ ((T:ℝ)/(16:ℝ)^j)^m*cNormal m := by
  calc
    _ = _ := even_moment (hB.hasLaw_sub (clock T (j+1) i) (clock T j (i/16))) m
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg _)
      (edge_variance T j i) m) (cNormal_nonneg m)

/-- Total powered price of all child-parent jumps at one level. -/
def row {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m j : ℕ) (ω : Ω) : ℝ :=
  ((4:ℝ)^m)^j * ∑ i ∈ Finset.range (16^(j+1)+1), |edge B T j i ω|^(2*m)

private theorem row_nn {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m j : ℕ) (ω : Ω) :
    0 ≤ row B T m j ω := by unfold row; positivity

private theorem row_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (m j : ℕ) : Integrable (row B T m j) P :=
  (integrable_finsetSum _ (fun i _ => edge_integrable hB T m j i)).const_mul _

theorem row_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) (m j : ℕ) :
    (∫ ω, row B T m j ω ∂P) ≤ (17*(T:ℝ)^m*cNormal m) *
      (16*((4:ℝ)^m/(16:ℝ)^m))^j := by
  let s := Finset.range (16^(j+1)+1)
  let K := ((T:ℝ)/16^j)^m*cNormal m
  have hK : 0 ≤ K := mul_nonneg (by positivity) (cNormal_nonneg m)
  have hc : (s.card:ℝ) ≤ 17*(16:ℝ)^j := by
    have hcn : s.card ≤ 17*16^j := by
      simp only [s,Finset.card_range,pow_succ]; have hpow : 0 < (16:ℕ)^j := by positivity
      omega
    exact_mod_cast hcn
  have swap : ((16:ℝ)^j)^m = ((16:ℝ)^m)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j m]
  calc
    _ = ((4:ℝ)^m)^j * ∑ i ∈ s, ∫ ω, |edge B T j i ω|^(2*m) ∂P := by
      unfold row
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => edge_integrable hB T m j i)]
    _ ≤ ((4:ℝ)^m)^j * ∑ _i ∈ s, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ => edge_bound hB T m j i
    _ ≤ ((4:ℝ)^m)^j * ((17*(16:ℝ)^j)*K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hK
    _ = _ := by simp only [K,mul_pow,div_pow,swap]; ring

/-- The weighted sum is finite in L¹. -/
def pathBound {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (row B T m j ω)

theorem bound_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {m : ℕ} (hm : 3 ≤ m) :
    (∀ᵐ ω ∂P, pathBound B T m ω < ⊤) ∧ Integrable (fun ω => (pathBound B T m ω).toReal) P := by
  let l := 16*((4:ℝ)^m/(16:ℝ)^m)
  let c := 17*(T:ℝ)^m*cNormal m
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hl : l < 1 := by
    have hx : ((1/4:ℝ)^m) ≤ (1/4:ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have he : l = 16*(1/4:ℝ)^m := by dsimp [l]; rw [← div_pow]; norm_num
    rw [he]; norm_num at hx; linarith
  have hseries : Summable (fun j:ℕ => c*l^j) := (summable_geometric_of_lt_one hl0 hl).mul_left c
  have he (j : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (row B T m j ω)) P :=
    (row_int hB T m j).aemeasurable.ennreal_ofReal
  have hbudget : AEMeasurable (pathBound B T m) P := AEMeasurable.tsum he
  have hf : (∫⁻ ω, pathBound B T m ω ∂P) < ⊤ := by
    unfold pathBound
    rw [lintegral_tsum he]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun j => ?_)) hseries.tsum_ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (row_int hB T m j) (.of_forall (row_nn B T m j))]
    exact ENNReal.ofReal_le_ofReal (row_bound hB T m j)
  exact ⟨ae_lt_top' hbudget hf.ne,integrable_toReal_of_lintegral_ne_top hbudget hf.ne⟩

/-- A single budget bounds every parent edge, including ties and grid endpoints. -/
theorem edge_from_bound {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {m : ℕ}
    (hm : 0 < m) (ω : Ω) (hf : pathBound B T m ω < ⊤) {A : ℝ} (hA : 0 ≤ A)
    (hprice : (pathBound B T m ω).toReal ≤ A^(2*m))
    (j i : ℕ) (hi : i ≤ 16^(j+1)) : (2:ℝ)^j * |edge B T j i ω| ≤ A := by
  have he := ENNReal.toReal_mono hf.ne (ENNReal.le_tsum (f:=fun k => ENNReal.ofReal (row B T m k ω)) j)
  rw [ENNReal.toReal_ofReal (row_nn _ _ _ _ _)] at he
  have hs := Finset.single_le_sum (f:=fun i => |edge B T j i ω|^(2*m))
    (s:=Finset.range (16^(j+1)+1)) (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : i < 16^(j+1)+1))
  have hid : ((2:ℝ)^j)^(2*m) = ((4:ℝ)^m)^j := by
    rw [← pow_mul, Nat.mul_comm j (2*m), pow_mul, pow_mul]
    norm_num
  have hh : ((2:ℝ)^j * |edge B T j i ω|)^(2*m) ≤ A^(2*m) := by
    rw [mul_pow,hid]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (he.trans hprice)
  exact le_of_not_gt fun e => (not_lt_of_ge hh) (pow_lt_pow_left₀ e hA (by omega))

/-- Telescoping is deterministic. The rational geometric prices reach at
most 2*A in addition to one initial endpoint price. -/
theorem grid_envelope {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    {A : ℝ} (hA : 0 ≤ A) (h0 : |B 0 ω| ≤ A) (hT : |B T ω| ≤ A)
    (he : ∀ j i, i ≤ 16^(j+1) → (2:ℝ)^j * |edge B T j i ω| ≤ A) :
    ∀ j i, i ≤ 16^j → |B (clock T j i) ω| ≤ 3*A := by
  have H (j i : ℕ) (hi : i ≤ 16^j) : |B (clock T j i) ω| ≤ (3-2/(2:ℝ)^j)*A := by
    induction j generalizing i with
    | zero =>
      have h : i=0 ∨ i=1 := by simp only [pow_zero] at hi; omega
      rcases h with rfl | rfl
      · have e0 : (3-2/(2:ℝ)^0)*A = A := by norm_num
        rw [e0]; simpa [clock] using h0
      · have e0 : (3-2/(2:ℝ)^0)*A = A := by norm_num
        rw [e0]; simpa [clock] using hT
    | succ j ih =>
      have hp : i/16 ≤ 16^j := by rw [pow_succ] at hi; omega
      have hprev := ih _ hp
      have hp2 : 0 < (2:ℝ)^j := by positivity
      have hd : |edge B T j i ω| ≤ A/(2:ℝ)^j := (le_div_iff₀ hp2).2 (by simpa [mul_comm] using he j i hi)
      have htri : |B (clock T (j+1) i) ω| ≤ |B (clock T j (i/16)) ω|+|edge B T j i ω| := by
        calc
          _ = |B (clock T j (i/16)) ω + edge B T j i ω| := by congr 1; unfold edge; ring
          _ ≤ _ := abs_add_le _ _
      calc
        _ ≤ _ := htri
        _ ≤ _ := add_le_add hprev hd
        _ = _ := by rw [pow_succ]; field_simp [hp2.ne']; ring
  intro j i hi
  exact (H j i hi).trans (mul_le_mul_of_nonneg_right (by have hd : 0 ≤ 2/(2:ℝ)^j := (by positivity); linarith) hA)

/-- Extend the cofinal mesh bound to all normalized times. -/
theorem all_times {X : ℝ≥0 → ℝ} (hX : Continuous X) (T : ℝ≥0) (A : ℝ)
    (hgrid : ∀ j i, i ≤ 16^j → |X (clock T j i)| ≤ A) :
    ∀ t ∈ Icc (0:ℝ) 1, |X (T*t.toNNReal)| ≤ A := by
  intro t ht
  by_contra! e
  have hf : Continuous (fun s:ℝ => A-|X (T*s.toNNReal)|) :=
    continuous_const.sub (hX.comp (continuous_const.mul continuous_real_toNNReal)).abs
  obtain ⟨N,hN⟩ := OUExitLimit.detects_negative hf.continuousOn ht (show A-|X (T*t.toNNReal)|<0 by linarith)
  obtain ⟨i,hi,hex⟩ := hN (4*N) (by omega)
  have eqpow : (2:ℕ)^(4*N)=16^N := by rw [pow_mul]; norm_num
  have eqt : T*(OUExitLimit.node (4*N) i).toNNReal = clock T N i := by
    apply NNReal.eq
    simp only [OUExitLimit.node,eqpow,clock,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast,
      NNReal.coe_ofNat,Nat.cast_pow,Nat.cast_ofNat,Real.toNNReal_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)/(16:ℝ)^N)]
    simp only [NNReal.coe_mk]
    ring
  rw [eqt] at hex
  have := hgrid N i (eqpow ▸ hi)
  linarith

/-- Every polynomial order has a single measurable Brownian envelope on the
entire finite interval, not a family of supremum estimates depending on n.
The endpoint variance T=0 is allowed. -/
theorem brownian_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (T : ℝ≥0) (p : ℕ) : ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧
    Integrable (fun ω => (1+M ω)^p) P ∧
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ T → |B u ω| ≤ M ω := by
  let m := p+3
  let q := 2*m
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hq : q ≠ 0 := by dsimp [q,m]; omega
  have hpq : p ≤ q := by dsimp [q,m]; omega
  let W := pathBound B T m
  obtain ⟨hfin,hWi⟩ := bound_estimate hB.toIsPreBrownianReal T hm
  let F := fun ω => 1+|B T ω|^q+(W ω).toReal
  let A := fun ω => (F ω)^((q:ℝ)⁻¹)
  have hFpos (ω : Ω) : 1 ≤ F ω := by
    dsimp only [F]
    linarith [pow_nonneg (abs_nonneg (B T ω)) q, ENNReal.toReal_nonneg (a:=W ω)]
  have hF0 (ω : Ω) : 0 ≤ F ω := zero_le_one.trans (hFpos ω)
  have hA1 (ω : Ω) : 1 ≤ A ω := Real.one_le_rpow (hFpos ω) (by positivity)
  have hA0 (ω : Ω) : 0 ≤ A ω := zero_le_one.trans (hA1 ω)
  have hAq (ω : Ω) : A ω^q = F ω := Real.rpow_inv_natCast_pow (hF0 ω) hq
  have hLp : MemLp (B T) (q:ℝ≥0∞) P := (hB.hasLaw_eval T).hasGaussianLaw.memLp (by simp)
  have hTi : Integrable (fun ω => |B T ω|^q) P := by simpa only [Real.norm_eq_abs] using hLp.integrable_norm_pow'
  have hFi : Integrable F P := ((integrable_const (1:ℝ)).add hTi).add hWi
  have hAm : AEMeasurable A P := hFi.aemeasurable.pow_const _
  have hMi : Integrable (fun ω => (1+3*A ω)^p) P := by
    apply (hFi.const_mul ((4:ℝ)^q)).mono'
    · exact ((aemeasurable_const.add (aemeasurable_const.mul hAm)).pow_const p).aestronglyMeasurable
    · refine .of_forall fun ω => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith [hA0 ω]) _)]
      calc
        _ ≤ (4*A ω)^p := pow_le_pow_left₀ (by linarith [hA0 ω]) (by linarith [hA1 ω]) _
        _ ≤ (4*A ω)^q := pow_le_pow_right₀ (by linarith [hA1 ω]) hpq
        _ = _ := by rw [mul_pow,hAq]
  let M := fun ω => max 0 (3*hAm.mk A ω)
  have hMe : M =ᵐ[P] fun ω => 3*A ω := by
    filter_upwards [hAm.ae_eq_mk] with ω e
    dsimp [M]; rw [← e,max_eq_right (by linarith [hA0 ω])]
  refine ⟨M,measurable_const.max (measurable_const.mul hAm.measurable_mk),fun _ => le_max_left _ _,?_,?_⟩
  · exact hMi.congr (hMe.symm.mono (fun _ e => by simp only [e]))
  · filter_upwards [hMe,hfin,hB.cont,hB.eval_zero_ae_eq_zero] with ω he hf hcont h0
    rw [he]
    have hT : |B T ω| ≤ A ω := by
      apply le_of_not_gt
      intro H
      have hh := pow_lt_pow_left₀ H (hA0 ω) hq
      rw [hAq] at hh
      dsimp [F] at hh
      linarith [ENNReal.toReal_nonneg (a:=W ω)]
    have hpW : (W ω).toReal ≤ A ω^(2*m) := by
      change (W ω).toReal ≤ A ω^q; rw [hAq]; dsimp [F]
      linarith [pow_nonneg (abs_nonneg (B T ω)) q]
    have hgrid := grid_envelope B T ω (hA0 ω) (by simpa [h0] using hA0 ω) hT
      (edge_from_bound B T (by omega : 0<m) ω hf (hA0 ω) hpW)
    have hall := all_times hcont T (3*A ω) hgrid
    intro u hu
    by_cases ht : T=0
    · have hu0 : u=0 := le_antisymm (ht ▸ hu) bot_le
      rw [hu0,h0,abs_zero]; linarith [hA0 ω]
    · have hv : u/T ≤ 1 := (div_le_iff₀ (pos_iff_ne_zero.mpr ht)).mpr (by simpa using hu)
      have hex := hall ((u/T : ℝ≥0):ℝ) ⟨NNReal.coe_nonneg _,by exact_mod_cast hv⟩
      have e : T*((u/T : ℝ≥0):ℝ).toNNReal = u := by
        rw [Real.toNNReal_coe,mul_div_cancel₀ _ ht]
      rw [e] at hex
      exact hex

/-- Brownian clock for the generator Δ − x·∇. -/
def ouTime (s : ℝ) : ℝ≥0 := ((Real.exp (2*s)-1)/2).toNNReal

/-- A coordinate of the time-changed Brownian realization of OU. -/
def coord {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (y s : ℝ) (ω : Ω) :=
  Real.exp (-s)*(y+Real.sqrt 2*B (ouTime s) ω)

/-- Euclidean radius of the two transported coordinates. -/
def ouRadius {Ω : Type*} (B₀ B₁ : ℝ≥0 → Ω → ℝ) (y₀ y₁ s : ℝ) (ω : Ω) :=
  Real.sqrt ((coord B₀ y₀ s ω)^2+(coord B₁ y₁ s ω)^2)

/-- Measurable supremum majorant for the planar OU radius. Independence is
not needed: each coordinate's Brownian law and almost sure continuity suffice. -/
theorem ou_radius_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B₀ B₁ : ℝ≥0 → Ω → ℝ}
    (h₀ : IsBrownianReal B₀ P) (h₁ : IsBrownianReal B₁ P) (H y₀ y₁ : ℝ) (p : ℕ) :
    ∃ M : Ω → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ Integrable (fun ω => (1+M ω)^p) P ∧
      ∀ᵐ ω ∂P, ∀ s ∈ Icc (0:ℝ) H, 0 ≤ ouRadius B₀ B₁ y₀ y₁ s ω ∧
        ouRadius B₀ B₁ y₀ y₁ s ω ≤ M ω := by
  obtain ⟨M₀,hm₀,hp₀,hi₀,ha₀⟩ := brownian_envelope h₀ (ouTime H) p
  obtain ⟨M₁,hm₁,hp₁,hi₁,ha₁⟩ := brownian_envelope h₁ (ouTime H) p
  let b := Real.sqrt 2
  let a := 1+|y₀|+|y₁|
  let C := a+2*b
  let M := fun ω => |y₀|+|y₁|+b*(M₀ ω+M₁ ω)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM (ω : Ω) : 0 ≤ M ω := by dsimp [M]; exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hb (add_nonneg (hp₀ ω) (hp₁ ω)))
  have hMm : Measurable M := measurable_const.add (measurable_const.mul (hm₀.add hm₁))
  refine ⟨M,hMm,hM,?_,?_⟩
  · apply ((hi₀.add hi₁).const_mul (C^p)).mono'
    · exact ((measurable_const.add hMm).pow_const p).aestronglyMeasurable
    · refine .of_forall fun ω => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith [hM ω]) _)]
      have hp0 : 0 ≤ (1+M₀ ω)^p := pow_nonneg (by linarith [hp₀ ω]) _
      have hp1 : 0 ≤ (1+M₁ ω)^p := pow_nonneg (by linarith [hp₁ ω]) _
      rcases le_total (M₀ ω) (M₁ ω) with h|h
      · have hbound : 1+M ω ≤ C*(1+M₁ ω) := by
          change 1+(|y₀|+|y₁|+b*(M₀ ω+M₁ ω)) ≤ (1+|y₀|+|y₁|+2*b)*(1+M₁ ω)
          have ha' : 0 ≤ 1+|y₀|+|y₁| := by positivity
          nlinarith [mul_nonneg ha' (hp₁ ω),mul_le_mul_of_nonneg_left h hb]
        calc
          _ ≤ (C*(1+M₁ ω))^p := pow_le_pow_left₀ (by linarith [hM ω]) hbound _
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by simp only [Pi.add_apply]; linarith) (pow_nonneg hC _)
      · have hbound : 1+M ω ≤ C*(1+M₀ ω) := by
          change 1+(|y₀|+|y₁|+b*(M₀ ω+M₁ ω)) ≤ (1+|y₀|+|y₁|+2*b)*(1+M₀ ω)
          have ha' : 0 ≤ 1+|y₀|+|y₁| := by positivity
          nlinarith [mul_nonneg ha' (hp₀ ω),mul_le_mul_of_nonneg_left h hb]
        calc
          _ ≤ (C*(1+M₀ ω))^p := pow_le_pow_left₀ (by linarith [hM ω]) hbound _
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by simp only [Pi.add_apply]; linarith) (pow_nonneg hC _)
  · filter_upwards [ha₀,ha₁] with ω h0 h1
    intro s hs
    have hclock : ouTime s ≤ ouTime H := by unfold ouTime; apply Real.toNNReal_le_toNNReal; gcongr; exact hs.2
    have hbnd (B : ℝ≥0 → Ω → ℝ) (y D : ℝ) (hD : |B (ouTime s) ω| ≤ D) :
        |coord B y s ω| ≤ |y|+b*D := by
      have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
      calc
        _ = Real.exp (-s) * |y+b*B (ouTime s) ω| := by rw [coord,abs_mul,abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 * |y+b*B (ouTime s) ω| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
        _ ≤ _ := by simp only [one_mul]; exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_nonneg hb]; gcongr)
    refine ⟨Real.sqrt_nonneg _,?_⟩
    let x := coord B₀ y₀ s ω
    let z := coord B₁ y₁ s ω
    have hrad : ouRadius B₀ B₁ y₀ y₁ s ω ≤ |x|+|z| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
      change x^2+z^2 ≤ (|x|+|z|)^2
      nlinarith [sq_abs x,sq_abs z,mul_nonneg (abs_nonneg x) (abs_nonneg z)]
    have hxb := hbnd B₀ y₀ (M₀ ω) (h0 _ hclock)
    have hzb := hbnd B₁ y₁ (M₁ ω) (h1 _ hclock)
    exact hrad.trans (by change |coord B₀ y₀ s ω|+|coord B₁ y₁ s ω| ≤ M ω; dsimp only [M]; linarith)

end HearingTetrahedra.CrossMoment.OUSupMoment
