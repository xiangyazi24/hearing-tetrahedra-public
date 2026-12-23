import HearingTetrahedra.GermFormula.BlockMotionTilt

/-!
# Finite forward paths with a terminal test and an absorbing barrier

The forward path density is propagated one sample at a time. Reversibility
is used only for the one-step scalar density. In particular, the endpoint
is integrated; it is not fixed at zero as in the circular bridge law.
-/

noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude

open Real Finset Set MeasureTheory BridgeLaw
open scoped ENNReal BigOperators

/-- Last observed point, with base point zero on the empty path. -/
def lastPoint : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, y => y (Fin.last n)

private theorem measurable_last (n : ℕ) : Measurable (lastPoint n) := by
  cases n <;> first | exact measurable_const | exact measurable_pi_apply _

/-- A zero-or-one mark at one sample. -/
def safeMark (b x : ℝ) : ℝ≥0∞ := (Iic b).indicator (fun _ => 1) x

private theorem measurable_mark (b : ℝ) : Measurable (safeMark b) :=
  measurable_const.indicator measurableSet_Iic

/-- Product of the forward step densities, with one barrier mark at
each *new* position, including the terminal point. -/
def pathMass (b h : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞
  | 0,_ => 1
  | n+1,y => pathMass b h n (Fin.init y) *
    gaussDensity h (y (Fin.last n) - lastPoint n (Fin.init y)) * safeMark b (y (Fin.last n))

private theorem measurable_init (n : ℕ) :
    Measurable (Fin.init : (Fin (n+1) → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc

private theorem measurable_mass (b h : ℝ) (n : ℕ) : Measurable (pathMass b h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((ih.comp (measurable_init n)).mul
      ((measurable_gaussDensity h).comp ((measurable_pi_apply _).sub
      ((measurable_last n).comp (measurable_init n))))).mul
      ((measurable_mark b).comp (measurable_pi_apply _))

/-- Exact unpinned forward-position integral, with any measurable
terminal mark. The scalar heat kernel changes sign in the argument
when the last step is viewed backwards. -/
theorem positions_kernel (b h : ℝ) (m : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Fin (m+1) → ℝ, pathMass b h (m+1) y * F (lastPoint (m+1) y)) =
      ∫⁻ x in Iic b, halfLine b h m x * F x := by
  induction m generalizing F with
  | zero =>
    have hG : Measurable (fun y : Fin 1 → ℝ => pathMass b h 1 y * F (lastPoint 1 y)) :=
      (measurable_mass b h _).mul (hF.comp (measurable_last _))
    rw [volume_pi]
    refine (lintegral_pi_snoc (volume : Measure ℝ) hG).trans ?_
    rw [← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Iic b
    · have h0 : ∀ d : Fin 0 → ℝ, Fin.snoc (α := fun _ => ℝ) d x 0 = x :=
        fun d => Fin.snoc_last (α := fun _ => ℝ) x d
      simp [pathMass,lastPoint,safeMark,hx,h0,halfLine,Measure.pi_of_empty _ isEmptyElim]
    · have h0 : ∀ d : Fin 0 → ℝ, Fin.snoc (α := fun _ => ℝ) d x 0 = x :=
        fun d => Fin.snoc_last (α := fun _ => ℝ) x d
      simp [pathMass,lastPoint,safeMark,hx,h0,halfLine]
  | succ m ih =>
    have hG : Measurable (fun y : Fin (m+2) → ℝ => pathMass b h (m+2) y * F (lastPoint (m+2) y)) :=
      (measurable_mass b h _).mul (hF.comp (measurable_last _))
    rw [volume_pi]
    refine (lintegral_pi_snoc (volume : Measure ℝ) hG).trans ?_
    rw [← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Iic b
    · rw [indicator_of_mem hx,← volume_pi]
      simp only [pathMass, Fin.init_snoc, Fin.snoc_last, lastPoint, safeMark, indicator_of_mem hx,
        mul_one]
      let f := fun y : ℝ => gaussDensity h (x-y)*F x
      have hm : Measurable f := ((measurable_gaussDensity h).comp (measurable_const.sub measurable_id)).mul
        measurable_const
      calc
        _ = ∫⁻ y : Fin (m+1) → ℝ, pathMass b h (m+1) y * f (lastPoint (m+1) y) := by
          apply lintegral_congr; intro y
          simp only [f,lastPoint,pathMass,safeMark,mul_assoc]
        _ = _ := by
          rw [ih hm,halfLine,← lintegral_mul_const _ (by
            exact ((measurable_gaussDensity h).comp (measurable_id.sub measurable_const)).mul
              (measurable_halfLine _ _ _))]
          apply lintegral_congr; intro y
          rw [show gaussDensity h (y-x) = gaussDensity h (x-y) by
            rw [← gaussDensity_neg h (y-x),neg_sub]]
          dsimp [f]
          ac_rfl
    · simp [pathMass,lastPoint,safeMark,hx]

/-- Coordinates from the independent increments to the measured positions. -/
def positions {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ := Fin.partialSum d i.succ

private lemma init_positions {n : ℕ} (d : Fin (n+1) → ℝ) :
    Fin.init (positions d) = positions (Fin.init d) := by
  funext i
  simp only [positions,Fin.init_def]
  exact (Fin.partialSum_init (f := d) i.succ).symm

private lemma last_positions {n : ℕ} (d : Fin n → ℝ) :
    lastPoint n (positions d) = Fin.partialSum d (Fin.last n) := by
  cases n with
  | zero => simp [lastPoint]
  | succ n => simp only [lastPoint,positions,Fin.succ_last]

private lemma last_positions_sum {n : ℕ} (d : Fin n → ℝ) :
    lastPoint n (positions d) = ∑ i, d i := by
  induction n with
  | zero => simp [lastPoint]
  | succ n ih =>
    rw [last_positions,← Fin.succ_last,Fin.partialSum_succ,← Fin.partialSum_init,
      ← last_positions,ih,Fin.sum_univ_castSucc]
    rfl

private theorem measured_product {n : ℕ} (b h : ℝ) (d : Fin n → ℝ) :
    pathMass b h n (positions d) =
      (∏ i, gaussDensity h (d i)) * (∏ i, safeMark b (positions d i)) := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [pathMass,init_positions,ih,Fin.prod_univ_castSucc (fun i => gaussDensity h (d i)),
      Fin.prod_univ_castSucc (fun i => safeMark b (positions d i))]
    have hstep : positions d (Fin.last n)-lastPoint n (positions (Fin.init d)) = d (Fin.last n) := by
      rw [last_positions,Fin.partialSum_init,positions,Fin.partialSum_succ,add_sub_cancel_left]
    rw [hstep]
    have hi (i : Fin n) : positions (Fin.init d) i = positions d i.castSucc :=
      congrFun (init_positions d).symm i
    simp_rw [hi]
    ac_rfl

/-- Testing all original forward positions under the motion with
negative drift. The barrier test is applied to cumulative increments,
and the right hand side integrates against the killed density. -/
theorem motion_grid_survival {t : ℝ} (ht : 0 < t) (b : ℝ) (m : ℕ) :
    (∫⁻ ω, ∏ i, safeMark b (positions
      (fun j : Fin (m+1) => gridIncrement t (m+1) ω j - t/(m+1:ℕ)) i) ∂bridgeProb ℝ) =
      ∫⁻ x in Iic b, halfLine b (t/(m+1:ℕ)) m x * ENNReal.ofReal (exp (-x/2-t/4)) := by
  let n := m+1
  let h := t/(n:ℝ)
  let F := fun d : Fin n → ℝ => ∏ i, safeMark b (positions d i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (measurable_mark _).comp (measurable_partialSum _)
  have hE : Measurable (fun x : ℝ => ENNReal.ofReal (exp (-x/2-t/4))) := by fun_prop
  let K := fun y : Fin n → ℝ => pathMass b h n y *
    ENNReal.ofReal (exp (-lastPoint n y/2-t/4))
  have hK : Measurable K := (measurable_mass _ _ _).mul (hE.comp (measurable_last _))
  change (∫⁻ ω, F (fun j => gridIncrement t n ω j-h) ∂bridgeProb ℝ) = _
  rw [drifted_motion_grid ht (Nat.succ_ne_zero m) hF]
  calc
    _ = ∫⁻ d : Fin n → ℝ, K (positions d) := by
      apply lintegral_congr
      intro d
      simp only [K,measured_product,last_positions_sum,F,h]
      ac_rfl
    _ = ∫⁻ y : Fin n → ℝ, K y := by
      rw [volume_pi]
      have hp := lintegral_partialSum (volume : Measure ℝ) n 0 hK
      simp only [zero_add] at hp
      exact hp
    _ = _ := positions_kernel b h m hE

end HearingTetrahedra.GermFormula.BlockAmplitude

