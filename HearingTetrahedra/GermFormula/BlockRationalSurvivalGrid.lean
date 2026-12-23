import HearingTetrahedra.GermFormula.BlockRationalSurvivalTransfer

/-! # Rational survival and both refining clocks

Rational wall tests include all ordinary dyadic times. An affine null-line
argument in the starting point removes tangencies simultaneously for the two
walls. Only then are the ordinary and time-changed grids compared. -/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set Filter MeasureTheory ProbabilityTheory
open CrossMoment
open OUExitLimit OUModePath OUCanonicalPaths OUKernelSetLaw OUMovingGuard OUGaussianKernel
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable {B : ℝ≥0 → Ω → ℝ}

private def ordinary (B : ℝ≥0 → Ω → ℝ) (x : Plane) (N : ℕ) (w : Fin 2 → Ω) (t : ℝ) :=
  uncontractedPath B x w ((N:ℝ)*t).toNNReal

private theorem ordinary_good (hB : IsBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {th : ℝ} (hth : 0<th) (hπ : th<π) (N : ℕ) :
    ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), ∀ᵐ w ∂product mu,
      ∀ᶠ n : ℕ in atTop, allowed (OUKilledDyadic.wedge th) (ordinary B (pair y) N w) n ↔
        survives th (ordinary B (pair y) N w) := by
  let a : Fin 2 → ℝ := ![1,-cos th]
  let b : Fin 2 → ℝ := ![0,sin th]
  let z := fun (w : Fin 2 → Ω) (i : Fin 2) (t : ℝ) => sqrt 2 * B ((N:ℝ)*t).toNNReal (w i)
  let W := fun w (i : Fin 2) t => a i*z w 0 t+b i*z w 1 t
  have hn (i : Fin 2) : a i ≠ 0 ∨ b i ≠ 0 := by
    fin_cases i
    · left; norm_num [a]
    · right; simpa [b] using (sin_pos_of_pos_of_lt_pi hth hπ).ne'
  have hm (n : ℕ) (i : Fin 2) (j : ℕ) : Measurable (fun w => W w i (node n j)) := by
    have h (i : Fin 2) : Measurable (fun w => z w i (node n j)) := measurable_const.mul
      ((hBm _).comp (measurable_pi_apply i))
    exact (measurable_const.mul (h 0)).add (measurable_const.mul (h 1))
  have hc : ∀ᵐ w ∂product mu, ∀ i, ContinuousOn (W w i) (Icc 0 1) := by
    have hh := ae_all_iff.mpr (fun i : Fin 2 => (projected hB i).cont)
    filter_upwards [hh] with w hw
    intro i
    have h (i : Fin 2) : Continuous (z w i) := continuous_const.mul ((hw i).comp
      (by fun_prop : Continuous (fun t : ℝ => ((N:ℝ)*t).toNNReal)))
    exact ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1))).continuousOn
  filter_upwards [almost_every_start_path (product mu) a b W hn hm hc] with y hy
  filter_upwards [hy] with w hw
  have gate (t : ℝ) : (∀ i, 0 < shifted a b W w y i t) ↔
      ordinary B (pair y) N w t ∈ OUKilledDyadic.wedge th := by
    change _ ↔ (0 < ordinary B (pair y) N w t 0 ∧
      0 < sin th * ordinary B (pair y) N w t 1 - cos th * ordinary B (pair y) N w t 0)
    rw [Fin.forall_fin_two]
    have ha : shifted a b W w y 0 t = ordinary B (pair y) N w t 0 := by
      simp [shifted,a,b,W,z,ordinary,pair,uncontractedPath]
    have hb : shifted a b W w y 1 t = sin th * ordinary B (pair y) N w t 1 -
        cos th * ordinary B (pair y) N w t 0 := by
      simp [shifted,a,b,W,z,ordinary,pair,uncontractedPath]; ring
    rw [ha,hb]
  filter_upwards [hw] with n h
  have A : GridSurvives (shifted a b W w y) n ↔
      allowed (OUKilledDyadic.wedge th) (ordinary B (pair y) N w) n :=
    ⟨fun u i hi => (gate _).mp (fun l => u l i hi),fun u l i hi => (gate _).mpr (u i hi) l⟩
  have C : Survives (shifted a b W w y) ↔ survives th (ordinary B (pair y) N w) :=
    ⟨fun u t ht => (gate _).mp (fun l => u l t ht),fun u l t ht => (gate _).mpr (u t ht) l⟩
  exact A.symm.trans (h.trans C)

omit [MeasurableSpace Ω] in
private theorem rational_implies_grid (th : ℝ) (N : ℕ) (x : Plane) (w : Fin 2 → Ω)
    (h : rationalInside th N x (fun i t => B t (w i))) (n : ℕ) :
    allowed (OUKilledDyadic.wedge th) (ordinary B x N w) n := by
  intro i hi
  let q : ℚ := (N:ℚ)*i/((2^n:ℕ):ℚ)
  have he : (q:ℝ)=(N:ℝ)*node n i := by simp [q,node]; ring
  have hs : (q:ℝ) ∈ Icc 0 (N:ℝ) := by
    rw [he]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (node_mem n i hi).1,
      by simpa using mul_le_mul_of_nonneg_left (node_mem n i hi).2 (Nat.cast_nonneg (α:=ℝ) N)⟩
  have hq : q ∈ Icc 0 (N:ℚ) := ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩
  have hw := h q hq
  rw [he] at hw
  exact hw

omit [MeasurableSpace Ω] in
private theorem ordinary_onto (th : ℝ) {N : ℕ} (hN : 0<N) (x : Plane) (w : Fin 2 → Ω) :
    survives th (ordinary B x N w) ↔
      ∀ s ∈ Icc 0 (N:ℝ≥0), uncontractedPath B x w s ∈ OUKilledDyadic.wedge th := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  constructor
  · intro H s hs
    have hle : (s:ℝ) ≤ (N:ℝ) := by exact_mod_cast hs.2
    have ht : (s:ℝ)/(N:ℝ) ∈ Icc 0 1 :=
      ⟨div_nonneg s.coe_nonneg hn.le,(div_le_one hn).mpr hle⟩
    have hclock : ((N:ℝ)*((s:ℝ)/(N:ℝ))).toNNReal = s := by
      rw [show (N:ℝ)*((s:ℝ)/(N:ℝ))=(s:ℝ) by field_simp]; simp
    simpa only [ordinary,hclock] using H _ ht
  · intro H t ht
    apply H
    exact ⟨zero_le,by
      have h : (N:ℝ)*t ≤ N := by simpa using mul_le_mul_of_nonneg_left ht.2 hn.le
      exact_mod_cast (show (((N:ℝ)*t).toNNReal:ℝ) ≤ N by
        rw [Real.coe_toNNReal _ (mul_nonneg hn.le ht.1)]; exact h)⟩

omit [MeasurableSpace Ω] in
private theorem strict_implies_rational (th : ℝ) (N : ℕ) (x : Plane) (w : Fin 2 → Ω)
    (hs : ∀ s ∈ Icc 0 (N:ℝ≥0), uncontractedPath B x w s ∈ OUKilledDyadic.wedge th) :
    rationalInside th N x (fun i t => B t (w i)) := by
  intro s ht
  apply hs
  refine ⟨zero_le,?_⟩
  have hp : (0:ℝ) ≤ (s:ℝ) := by exact_mod_cast ht.1
  change (((s:ℝ).toNNReal:ℝ)) ≤ (N:ℝ)
  rw [Real.coe_toNNReal _ hp]
  exact_mod_cast ht.2

/-- At a single good start, the event equivalence is independent of the
endpoint test. In particular it may be used with test sections varying with
the start, without interchanging uncountable exceptional sets. -/
theorem rational_iff_ou_grids (hB : IsBrownianReal B mu) (hBm : ∀ t, Measurable (B t))
    {th T : ℝ} (hth : 0<th) (hπ : th<π) (hT : 0<T) {N : ℕ} (hN : 0<N)
    (hclock : OUSupMoment.ouTime T=(N:ℝ≥0)) :
    ∀ᵐ x : Plane ∂volume, ∀ᵐ w ∂product mu,
      rationalInside th N x (fun i t => B t (w i)) ↔
        w ∈ every th (trajectory B x T) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have mp : MeasurePreserving e (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
    volume_preserving_piFinTwo _
  have he (x : Plane) : pair (e x)=x := by funext i; fin_cases i <;> rfl
  have h₁ := mp.quasiMeasurePreserving.ae (ordinary_good hB hBm hth hπ N)
  have h₂ := mp.quasiMeasurePreserving.ae (good_starts hB hBm hth hπ T)
  filter_upwards [h₁,h₂] with x hx hy
  simp only [he] at hx hy
  filter_upwards [hx,hy] with w hw hv
  have line : rationalInside th N x (fun i t => B t (w i)) ↔
      ∀ s ∈ Icc 0 (N:ℝ≥0), uncontractedPath B x w s ∈ OUKilledDyadic.wedge th := by
    refine ⟨fun H => ?_,strict_implies_rational _ _ _ _⟩
    obtain ⟨n,hn⟩ := hw.exists
    exact (ordinary_onto th hN x w).mp (hn.mp (rational_implies_grid th N x w H n))
  have ou : w ∈ every th (trajectory B x T) ↔ survives th (trajectory B x T w) := by
    constructor
    · intro H
      obtain ⟨n,hn⟩ := hv.exists
      exact hn.mp (Set.mem_iInter.mp H n)
    · intro H
      exact Set.mem_iInter.mpr (fun n i hi => H _ (node_mem n i hi))
  rw [line,ou,strictSurvival_uncontracted B x th hT w,hclock]

end HearingTetrahedra.GermFormula.BlockAmplitude
