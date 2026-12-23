import HearingTetrahedra.BridgeGerm.CriticalDrift
import HearingTetrahedra.BridgeGerm.LocalConvergence
import HearingTetrahedra.BridgeGerm.RecordError

/-!
# The limit of the amplitude

If the rate at the anchors stays within a bounded amount of its maximum, and the anchors separate
from each other and from the ends, the amplitude of record increments converges to the product of
constants depending on one direction each.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

/-- Comparison with a longer window decreases the last record increment. -/
theorem windowRecord_shift_le {K M : ℕ} (h : K ≤ M) (y : Fin (M + 1) × UnitTime → ℝ) :
    windowRecord M y ≤ windowRecord K fun p => y (⟨p.1 + (M - K), by omega⟩, p.2) := by
  have hlast : (⟨(Fin.last K : ℕ) + (M - K), by simp; omega⟩ : Fin (M + 1)) = Fin.last M := by
    ext
    simp only [Fin.val_last]
    omega
  have h1 : windowCell (fun p : Fin (K + 1) × UnitTime => y (⟨p.1 + (M - K), by omega⟩, p.2))
      (Fin.last K) = windowCell y (Fin.last M) :=
    congrArg (windowCell y) hlast
  rw [windowRecord, windowRecord, lastRecord, lastRecord, h1]
  refine tsub_le_tsub_left (Finset.sup_le fun k _ => ?_) _
  exact Finset.le_sup (f := fun i : Fin M => windowCell y i.castSucc)
    (Finset.mem_univ (⟨k + (M - K), by omega⟩ : Fin M))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The window constants decrease in the window length. -/
theorem windowConst_antitone (x : V) : Antitone fun K => windowConst K x := by
  intro K M h
  have hoff (p : Fin (K + 1) × UnitTime) :
      offset M (⟨p.1 + (M - K), by omega⟩, p.2) = offset K p := by
    simp only [offset]
    rw [Nat.cast_add, Nat.cast_sub h]
    ring
  have hKM : (K : ℝ) ≤ M := by exact_mod_cast h
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hb (p : Fin (K + 1) × UnitTime) := (offset_bounds p).1
  let G : (Fin (K + 1) × UnitTime → ℝ) → ℝ≥0∞ := fun y =>
    windowRecord K fun p => y p - ‖x‖ ^ 2 * |offset K p|
  have hG : Measurable G := (measurable_windowRecord K).comp (by fun_prop)
  calc windowConst M x ≤ ∫⁻ ω, G (fun p => noise (timeBasis V)
        (increment (M + offset K p) M x) ω) ∂bridgeProb V := by
        refine lintegral_mono fun ω => (windowRecord_shift_le h _).trans (le_of_eq ?_)
        simp only [G, hoff]
    _ = windowConst K x := lintegral_noise_family_eq (timeBasis V) (timeBasis V)
        (fun p => increment (M + offset K p) M x) (fun p => increment (K + offset K p) K x)
        (fun p q => by
          rw [inner_increment_increment (hK0.trans hKM) (by linarith [hb p]) (hK0.trans hKM)
            (by linarith [hb q]), inner_increment_increment hK0 (by linarith [hb p]) hK0
            (by linarith [hb q]), overlap_self, overlap_self]) hG

/-- The window constants are finite. -/
theorem windowConst_ne_top (K : ℕ) (x : V) : windowConst K x ≠ ⊤ := by
  have h := lintegral_iSup_exp_increment_pow_ne_top (K.cast_nonneg (α := ℝ)) x 1
  simp only [pow_one] at h
  refine ne_top_of_le_ne_top h (lintegral_mono fun ω => (lastRecord_le _ _).trans ?_)
  refine iSup_mono fun q => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hoff : offset K (Fin.last K, q) = (q : ℚ) := by simp [offset]
  simp only [hoff]
  have : 0 ≤ ‖x‖ ^ 2 * |((q : ℚ) : ℝ)| := by positivity
  linarith

/-- The limiting contribution of one anchor. -/
def anchorConst (x : V) : ℝ≥0∞ := ⨅ K, windowConst K x

omit [MeasurableSpace V] [BorelSpace V] in
/-- The window constants converge to the anchor constant. -/
theorem tendsto_windowConst (x : V) :
    Tendsto (fun K => windowConst K x) atTop (𝓝 (anchorConst x)) :=
  tendsto_atTop_iInf (windowConst_antitone x)

/-- The anchor constant is finite. -/
theorem anchorConst_ne_top (x : V) : anchorConst x ≠ ⊤ :=
  ne_top_of_le_ne_top (windowConst_ne_top 0 x) (iInf_le _ 0)

variable {I : Type*} [Fintype I]

/-- Anchors separate from each other and from the ends of the time interval. -/
def Separates (N : ℕ → ℕ) (t : ℕ → I → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n in atTop, (∀ i, d ≤ t n i ∧ t n i + d < N n) ∧
    ∀ i j, i ≠ j → (d : ℝ) ≤ |(t n i : ℝ) - t n j|

omit [MeasurableSpace V] [BorelSpace V] in
/-- At nearly maximal separating anchors the slopes tend to zero. -/
theorem tendsto_slope (a : I → V) {N : ℕ → ℕ} {t : ℕ → I → ℕ} (hN : Tendsto N atTop atTop)
    (hsep : Separates N t) {F : ℕ → ℝ} {D : ℝ}
    (hF : ∀ᶠ n in atTop, ∀ s : I → ℕ, (∀ i, s i < N n) → rate (N n) a s ≤ F n)
    (hD : ∀ᶠ n in atTop, F n - D ≤ rate (N n) a (t n)) (i : I) :
    Tendsto (fun n => slope (N n) a (t n) i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (max 0 (2 * D / ε))
  have hd0 : (0 : ℝ) < d := (le_max_left _ _).trans_lt hd
  have hd1 : D / d < ε / 2 := by
    have h1 := (le_max_right 0 (2 * D / ε)).trans_lt hd
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hd0]
    linarith
  have hlim : Tendsto (fun n => (d : ℝ) / N n * ‖a i‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (d : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hN)).mul_const (‖a i‖ ^ 2)
  filter_upwards [hsep d, hF, hD, hlim.eventually (gt_mem_nhds (half_pos hε))] with n h1 h2 h3 h4
  have h5 := h1.1 i
  have h6 := abs_slope_le (by omega) a (fun j => by have := h1.1 j; omega) h2 h3 i
    (by exact_mod_cast hd0) (fun j hj => h1.2 j i hj) h5.1 h5.2 (fun j => by have := h1.1 j; omega)
  rw [Real.dist_eq, sub_zero]
  linarith

/-- The local amplitude at nearly maximal separating anchors converges. -/
theorem tendsto_localAmplitude_of_separates (K : ℕ) (a : I → V) {N : ℕ → ℕ} {t : ℕ → I → ℕ}
    (hN : Tendsto N atTop atTop) (hsep : Separates N t) {F : ℕ → ℝ} {D : ℝ}
    (hF : ∀ᶠ n in atTop, ∀ s : I → ℕ, (∀ i, s i < N n) → rate (N n) a s ≤ F n)
    (hD : ∀ᶠ n in atTop, F n - D ≤ rate (N n) a (t n)) :
    Tendsto (fun n => localAmplitude K (N n) a (t n)) atTop (𝓝 (∏ i, windowConst K (a i))) := by
  have hε : Tendsto (fun n => ((K : ℝ) + 1) * ∑ i, |slope (N n) a (t n) i|) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_slope a hN hsep hF hD i).abs).const_mul ((K : ℝ) + 1)
  refine tendsto_localAmplitude K a hN ((hsep (K + 1)).mono fun n h i => ?_)
    ((hsep (K + 1)).mono fun n h i j hij => ?_) hε ((hsep (K + 1)).mono fun n h i p => ?_)
  · have := h.1 i
    omega
  · have := h.2 i j hij
    push_cast at this
    exact this
  · have h1 := h.1 i
    have h2 : ((K + 1 : ℕ) : ℝ) ≤ t n i := by exact_mod_cast h1.1
    have h3 : (t n i : ℝ) + (K + 1 : ℕ) ≤ N n := by exact_mod_cast h1.2.le
    have h4 := offset_bounds p
    push_cast at h2 h3
    rw [windowVector, inner_score_increment (by omega) a (fun j => by have := h.1 j; omega) i
      (fun j hj => h.2 j i hj) (by push_cast; exact abs_offset_le p) (by linarith [h4.1])
      (by linarith [h4.2]), sub_add_cancel, abs_mul, mul_comm]
    exact mul_le_mul (abs_offset_le p) (Finset.single_le_sum
      (f := fun i => |slope (N n) a (t n) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      (abs_nonneg _) (by positivity)

/-- **Limit of the amplitude.**  At nearly maximal separating anchors the amplitude converges to
the product of the anchor constants. -/
theorem tendsto_amplitude (a : I → V) (ha : ∀ i, a i ≠ 0) {N : ℕ → ℕ} {t : ℕ → I → ℕ}
    (hN : Tendsto N atTop atTop) (hsep : Separates N t) {F : ℕ → ℝ} {D : ℝ}
    (hF : ∀ᶠ n in atTop, ∀ s : I → ℕ, (∀ i, s i < N n) → rate (N n) a s ≤ F n)
    (hD : ∀ᶠ n in atTop, F n - D ≤ rate (N n) a (t n)) :
    Tendsto (fun n => amplitude (N n) a (t n)) atTop (𝓝 (∏ i, anchorConst (a i))) := by
  obtain ⟨C, r, hC, hr0, hr1, herr⟩ := exists_localAmplitude_le a ha D
  have hK : Tendsto (fun K => ∏ i, windowConst K (a i)) atTop (𝓝 (∏ i, anchorConst (a i))) :=
    ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => tendsto_windowConst (a i))
      fun i _ => anchorConst_ne_top (a i)
  have hE : Tendsto (fun K : ℕ => C * ENNReal.ofReal (r ^ K)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      hr0 hr1)
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  have hloc (K : ℕ) := tendsto_localAmplitude_of_separates K a hN hsep hF hD
  have hfin : ∏ i, anchorConst (a i) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ => anchorConst_ne_top (a i)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h1 : Tendsto (fun K => ∏ i, windowConst K (a i) - C * ENNReal.ofReal (r ^ K)) atTop
        (𝓝 (∏ i, anchorConst (a i))) := by
      simpa using ENNReal.Tendsto.sub hK hE (Or.inl hfin)
    refine le_of_tendsto' h1 fun K => ?_
    have h2 := ENNReal.Tendsto.sub (hloc K)
      (tendsto_const_nhds (x := C * ENNReal.ofReal (r ^ K)))
      (Or.inl (ENNReal.prod_ne_top fun i _ => windowConst_ne_top K (a i)))
    rw [← h2.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hsep K, hF, hD] with n h3 h4 h5
    exact tsub_le_iff_right.mpr (herr K (N n) (t n) (F n) h3.1 h4 h5)
  · refine ge_of_tendsto' hK fun K => ?_
    rw [← (hloc K).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [hsep K] with n h3
    exact amplitude_le_localAmplitude a fun i => (h3.1 i).1

end HearingTetrahedra.BridgeGerm
