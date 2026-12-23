import HearingTetrahedra.BridgeGerm.CellProduct

/-!
# Record increments on a window

The local record increment at an anchor is a continuous functional of the path on a window around
the anchor.  After tilting by the exponential of the path at all anchors, the expected product of
local record increments is the exponential moment of the path at the anchors times an amplitude that
involves only shifted increments on the windows.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- The amount by which the last of `K + 1` numbers exceeds the others. -/
def lastRecord (K : ℕ) (x : Fin (K + 1) → ℝ≥0∞) : ℝ≥0∞ :=
  x (Fin.last K) - Finset.univ.sup fun k : Fin K => x k.castSucc

/-- A local record increment depends only on a window of the sequence. -/
theorem localRecord_eq_lastRecord {K j : ℕ} (h : K ≤ j) (x : ℕ → ℝ≥0∞) :
    localRecord K x j = lastRecord K fun k => x (j - K + k) := by
  rw [localRecord, lastRecord, Fin.val_last, Nat.sub_add_cancel h]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i : Fin K => x (j - K + i.castSucc))
      (Finset.mem_univ ⟨k - (j - K), by omega⟩))
    simp only [Fin.castSucc_mk]
    congr 1
    omega
  · refine Finset.sup_le fun k _ => Finset.le_sup (f := x) (Finset.mem_Ico.mpr ?_)
    have := k.2
    simp only [Fin.val_castSucc]
    omega

/-- The last record increment is at most the last number. -/
theorem lastRecord_le (K : ℕ) (x : Fin (K + 1) → ℝ≥0∞) : lastRecord K x ≤ x (Fin.last K) :=
  tsub_le_self

/-- The last record increment is homogeneous. -/
theorem lastRecord_mul (K : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : Fin (K + 1) → ℝ≥0∞) :
    lastRecord K (fun k => c * x k) = c * lastRecord K x := by
  rw [lastRecord, lastRecord, ENNReal.mul_sub fun _ _ => hc]
  congr 1
  refine (Finset.apply_sup_eq_sup_comp (g := fun y => c * y) (fun y z => ?_) (by simp)).symm
  exact (mul_right_mono (a := c)).map_sup y z

/-- The suprema over cells of the exponential of a path on a window. -/
def windowCell {K : ℕ} (y : Fin (K + 1) × UnitTime → ℝ) (k : Fin (K + 1)) : ℝ≥0∞ :=
  ⨆ q, ENNReal.ofReal (Real.exp (y (k, q)))

/-- The record increment of the exponential of a path on a window. -/
def windowRecord (K : ℕ) (y : Fin (K + 1) × UnitTime → ℝ) : ℝ≥0∞ := lastRecord K (windowCell y)

/-- The window functional is measurable. -/
theorem measurable_windowRecord (K : ℕ) : Measurable (windowRecord K) := by
  have h (k : Fin (K + 1)) : Measurable fun y : Fin (K + 1) × UnitTime → ℝ => windowCell y k :=
    Measurable.iSup fun q => by fun_prop
  refine (h _).sub ?_
  simp only [Finset.sup_eq_iSup]
  exact Measurable.biSup _ (Finset.countable_toSet _) fun k _ => h _

/-- A small uniform change of the path changes the cell suprema by a factor close to one. -/
theorem windowCell_le {K : ℕ} {y z : Fin (K + 1) × UnitTime → ℝ} {δ : ℝ} (h : ∀ p, y p ≤ z p + δ)
    (k : Fin (K + 1)) : windowCell y k ≤ ENNReal.ofReal (Real.exp δ) * windowCell z k := by
  refine iSup_le fun q => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h (k, q)))) ?_
  rw [add_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right (le_iSup (fun q => ENNReal.ofReal (Real.exp (z (k, q)))) q) _

/-- The window functional is continuous under uniform convergence, at paths with finite cells. -/
theorem tendsto_windowRecord {K : ℕ} {y : ℕ → Fin (K + 1) × UnitTime → ℝ}
    {z : Fin (K + 1) × UnitTime → ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ p, |y n p - z p| ≤ δ n) (hfin : ∀ k, windowCell z k ≠ ⊤) :
    Tendsto (fun n => windowRecord K (y n)) atTop (𝓝 (windowRecord K z)) := by
  have hcell (k : Fin (K + 1)) :
      Tendsto (fun n => windowCell (y n) k) atTop (𝓝 (windowCell z k)) := by
    have hexp {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
        Tendsto (fun n => ENNReal.ofReal (Real.exp (s n)) * windowCell z k) atTop
          (𝓝 (windowCell z k)) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (s n))) atTop (𝓝 1) := by
        have := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hs)
        simpa [Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (hfin k))
    have hneg : Tendsto (fun n => -δ n) atTop (𝓝 0) := by simpa using hδ.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hexp hneg) (hexp hδ) ?_ ?_
    · filter_upwards [h] with n hn
      have h1 := windowCell_le (y := z) (z := y n) (δ := δ n)
        (fun p => by linarith [neg_abs_le (y n p - z p), hn p]) k
      calc ENNReal.ofReal (Real.exp (-δ n)) * windowCell z k ≤
          ENNReal.ofReal (Real.exp (-δ n)) *
            (ENNReal.ofReal (Real.exp (δ n)) * windowCell (y n) k) := mul_le_mul_right h1 _
        _ = windowCell (y n) k := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            simp
    · filter_upwards [h] with n hn
      exact windowCell_le (fun p => by linarith [le_abs_self (y n p - z p), hn p]) k
  exact ENNReal.Tendsto.sub (hcell _)
    (Tendsto.finset_sup_nhds_apply fun k _ => hcell _) (Or.inl (hfin _))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time of a window index, measured from the anchor. -/
def offset (K : ℕ) (p : Fin (K + 1) × UnitTime) : ℝ := (p.1 : ℕ) + ((p.2 : ℚ) : ℝ) - K

/-- Window times lie between minus the window length and one. -/
theorem offset_bounds {K : ℕ} (p : Fin (K + 1) × UnitTime) :
    -(K : ℝ) ≤ offset K p ∧ offset K p ≤ 1 := by
  have h1 : (0 : ℝ) ≤ (p.2 : ℚ) := by exact_mod_cast p.2.2.1
  have h2 : ((p.2 : ℚ) : ℝ) < 1 := by exact_mod_cast p.2.2.2
  have h3 : ((p.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp p.1.2
  have h4 : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
  constructor <;> simp only [offset] <;> linarith

/-- Window times are bounded by the window length plus one. -/
theorem abs_offset_le {K : ℕ} (p : Fin (K + 1) × UnitTime) : |offset K p| ≤ K + 1 := by
  have h := offset_bounds p
  have : (0 : ℝ) ≤ K := K.cast_nonneg
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

variable {I : Type*} [Fintype I]

/-- The vector representing the sum of the projected bridge values at the anchors. -/
def score (N : ℝ) (a : I → V) (t : I → ℕ) : TimeSpace V := ∑ i, pathVector N (t i) (a i)

/-- The logarithm of the exponential moment at the anchors. -/
def rate (N : ℝ) (a : I → V) (t : I → ℕ) : ℝ := ‖score N a t‖ ^ 2 / 2

/-- The increment of the bridge on the window of one anchor. -/
def windowVector (K : ℕ) (N : ℝ) (a : I → V) (t : I → ℕ) (i : I) (p : Fin (K + 1) × UnitTime) :
    TimeSpace V := pathVector N (t i + offset K p) (a i) - pathVector N (t i) (a i)

/-- The amplitude of local record increments at the anchors. -/
def localAmplitude (K : ℕ) (N : ℝ) (a : I → V) (t : I → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∏ i, windowRecord K (fun p => noise (timeBasis V) (windowVector K N a t i p) ω +
    ⟪score N a t, windowVector K N a t i p⟫) ∂bridgeProb V

/-- The expected product of local record increments is the exponential moment at the anchors times
the local amplitude. -/
theorem lintegral_prod_localRecord {K : ℕ} (N : ℝ) (a : I → V) {t : I → ℕ} (ht : ∀ i, K ≤ t i) :
    ∫⁻ ω, ∏ i, localRecord K (fun j => cell N (a i) j ω) (t i) ∂bridgeProb V =
      ENNReal.ofReal (Real.exp (rate N a t)) * localAmplitude K N a t := by
  let κ := I × (Fin (K + 1) × UnitTime)
  let F : (κ → ℝ) → ℝ≥0∞ := fun y => ∏ i, windowRecord K fun p => y (i, p)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_windowRecord K).comp (measurable_pi_lambda _ fun p => measurable_pi_apply (i, p))
  have h := lintegral_exp_noise_mul (timeBasis V) (score N a t)
    (fun p : κ => windowVector K N a t p.1 p.2) hF
  rw [localAmplitude, rate]
  refine Eq.trans (lintegral_congr_ae ?_) h
  have h1 : ∀ᵐ ω ∂bridgeProb V, ∀ p : κ, noise (timeBasis V) (windowVector K N a t p.1 p.2) ω =
      value N (a p.1) (t p.1 + offset K p.2) ω - value N (a p.1) (t p.1) ω :=
    ae_all_iff.mpr fun p => noise_sub (timeBasis V) _ _
  have h2 : ∀ᵐ ω ∂bridgeProb V,
      noise (timeBasis V) (score N a t) ω = ∑ i, value N (a i) (t i) ω :=
    ae_noise_sum (timeBasis V) fun i => pathVector N (t i) (a i)
  filter_upwards [h1, h2] with ω h3 h4
  rw [h4, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [F, h3]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [localRecord_eq_lastRecord (ht i), windowRecord, ← lastRecord_mul K ENNReal.ofReal_ne_top]
  congr 1
  funext k
  rw [cell, windowCell, ENNReal.mul_iSup]
  refine iSup_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel]
  have h5 : ((t i - K + k : ℕ) : ℝ) + ((q : ℚ) : ℝ) = t i + offset K (k, q) := by
    simp only [offset]
    rw [Nat.cast_add, Nat.cast_sub (ht i)]
    ring
  rw [h5]

/-- The limiting contribution of one anchor with a window of length `K`. -/
def windowConst (K : ℕ) (x : V) : ℝ≥0∞ :=
  ∫⁻ ω, windowRecord K (fun p => noise (timeBasis V) (increment (K + offset K p) K x) ω -
    ‖x‖ ^ 2 * |offset K p|) ∂bridgeProb V

end HearingTetrahedra.BridgeGerm
