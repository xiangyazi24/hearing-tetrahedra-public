import HearingTetrahedra.GermFormula.BlockPairedProbeLaw
import HearingTetrahedra.GermFormula.BlockElapsedTilt
import HearingTetrahedra.GermFormula.BlockLogTailLaw

/-!
# Recentered law of the shared crossing path

The cut is deterministic. Its likelihood is the endpoint weight and
the resulting equality holds on the product sigma algebra of *all*
rational times after the physical origin. The two halves, not the
two wall projections, become independent.
-/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open MeasureTheory ProbabilityTheory Set Real WithLp BridgeLaw
open scoped InnerProductSpace ENNReal

abbrev CutTimes (j : ℕ) := Ici (-(j:ℚ))

def cutMotion (D : PlanarBlock) (j : ℕ) (w : BridgeSpace BlockPlane)
    (s : CutTimes j) : BlockPlane :=
  forwardMotion D ((j:ℝ)+(s.val:ℝ)) w - forwardMotion D (j:ℝ) w

def cutSample (D : PlanarBlock) (j : ℕ) (w : TwoPaths BlockPlane)
    (s : CutTimes j) : BlockPlane := value D.q (-D.h) s.val w

def tiltDirection (D : PlanarBlock) := D.lam • (D.a+D.b)
def cutVector (D : PlanarBlock) (j : ℕ) := increment (j:ℝ) 0 (tiltDirection D)

private theorem time_gram (J s t : ℝ) :
    min (J+s) (J+t) - min (J+s) J - (min J (J+t) - min J J) =
      min (max (-s) 0) (max (-t) 0) + min (max s 0) (max t 0) := by
  have e1 : min (J+s) J = J + min s 0 := by rw [← min_add_add_left,add_zero]
  have e2 : min J (J+t) = J + min 0 t := by rw [← min_add_add_left,add_zero]
  rw [min_add_add_left,e1,e2,min_self]
  rcases le_total s 0 with hs|hs <;> rcases le_total t 0 with ht|ht
  · have h1 : max (-s) 0 = -s := max_eq_left (by linarith)
    have h2 : max (-t) 0 = -t := max_eq_left (by linarith)
    rw [h1,h2,max_eq_right hs,max_eq_right ht,min_eq_left hs,min_eq_right ht,min_neg_neg,
      min_self]
    linarith only [min_add_max s t]
  · have h1 : max (-s) 0 = -s := max_eq_left (by linarith)
    have h2 : max (-t) 0 = 0 := max_eq_right (by linarith)
    rw [h1,h2,max_eq_right hs,max_eq_left ht,min_eq_left (hs.trans ht),min_eq_left hs,
      min_eq_left ht,min_eq_right (show (0:ℝ) ≤ -s by linarith)]
    ring
  · have h1 : max (-s) 0 = 0 := max_eq_right (by linarith)
    have h2 : max (-t) 0 = -t := max_eq_left (by linarith)
    rw [h1,h2,max_eq_left hs,max_eq_right ht,min_eq_right (ht.trans hs),min_eq_right hs,
      min_eq_right ht,min_eq_left (show (0:ℝ) ≤ -t by linarith)]
    ring
  · have h1 : max (-s) 0 = 0 := max_eq_right (by linarith)
    have h2 : max (-t) 0 = 0 := max_eq_right (by linarith)
    rw [h1,h2,max_eq_left hs,max_eq_left ht,min_eq_right hs,min_eq_left ht,min_self]
    ring

private theorem joint_increment_gram (J s t : ℝ) (hJ : 0 ≤ J)
    (hs : 0 ≤ J+s) (ht : 0 ≤ J+t) (x y : BlockPlane) :
    ⟪increment (J+s) J x,increment (J+t) J y⟫_ℝ =
      ⟪increment (max (-s) 0) 0 x, increment (max (-t) 0) 0 y⟫_ℝ +
      ⟪increment (max s 0) 0 x,increment (max t 0) 0 y⟫_ℝ := by
  rw [inner_increment hs hJ ht hJ,
      inner_increment (le_max_right _ _) le_rfl (le_max_right _ _) le_rfl,
      inner_increment (le_max_right _ _) le_rfl (le_max_right _ _) le_rfl,time_gram]
  have e1 (a : ℝ) : min (max a 0) 0 = 0 := min_eq_right (le_max_right _ _)
  have e2 (a : ℝ) : min 0 (max a 0) = 0 := min_eq_left (le_max_right _ _)
  simp only [e1,e2,min_self,sub_zero,sub_self]
  ring

private theorem shift_gram (J s : ℝ) (hJ : 0 ≤ J) (hs : 0 ≤ J+s) (v e : BlockPlane) :
    ⟪increment J 0 v,increment (J+s) J e⟫_ℝ = 2*min 0 s*⟪v,e⟫_ℝ := by
  rw [inner_increment hJ le_rfl hs hJ]
  rw [show min J (J+s) = J + min 0 s by rw [← min_add_add_left,add_zero],
    min_self,min_eq_left hs,min_eq_left hJ]
  ring

private def axisP (i : Fin 2) : BlockPlane := EuclideanSpace.single i 1
private theorem proj_axis (v : BlockPlane) (i : Fin 2) : ⟪v,axisP i⟫_ℝ = v i := by
  simp [axisP,EuclideanSpace.inner_single_right]

private def cutOffset (D : PlanarBlock) (s : ℚ) : BlockPlane :=
  if s < 0 then (s:ℝ) • D.q else (s:ℝ) • (-D.h)

private theorem cut_offset_formula (D : PlanarBlock) (s : ℚ) :
    cutOffset D s = (2*min 0 (s:ℝ)) • tiltDirection D - (s:ℝ) • D.h := by
  have hbal : D.q + D.h = (2:ℝ) • tiltDirection D := by
    simpa [tiltDirection,smul_smul] using D.balance
  by_cases hs : s < 0
  · have hs' : (s:ℝ) ≤ 0 := by exact_mod_cast hs.le
    rw [cutOffset,if_pos hs,min_eq_right hs',mul_comm (2:ℝ),← smul_smul,← hbal,smul_add]
    abel
  · have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast le_of_not_gt hs
    simp [cutOffset,hs,min_eq_left hs']

private theorem cut_time_nonneg (j : ℕ) (s : CutTimes j) : 0 ≤ (j:ℝ)+(s.val:ℝ) := by
  have h : -(j:ℝ) ≤ (s.val:ℝ) := by exact_mod_cast s.prop
  linarith

/-- The Cameron-Martin weight, expressed solely using the endpoint.
The variance factor matches the normalization with generator Laplacian. -/
theorem tiltWeight_eq_endpoint (D : PlanarBlock) (j : ℕ) :
    ∀ᵐ w ∂bridgeProb BlockPlane, tiltWeight (timeBasis BlockPlane) (cutVector D j) w =
      positiveExp (D.lam * ⟪D.a+D.b,forwardMotion D (j:ℝ) w⟫_ℝ) := by
  have h1 := inner_motion_sub (j:ℝ) 0 (tiltDirection D)
  have hn : ‖cutVector D j‖^2/2 = (j:ℝ)*‖tiltDirection D‖^2 := by
    rw [← real_inner_self_eq_norm_sq,cutVector,
      inner_increment (by positivity) le_rfl (by positivity) le_rfl]
    simp only [min_self,min_eq_right (Nat.cast_nonneg j),min_eq_left (Nat.cast_nonneg j),
      sub_zero,sub_self,real_inner_self_eq_norm_sq]
    ring
  filter_upwards [h1] with w hw
  simp only [motion_zero,sub_zero] at hw
  unfold tiltWeight positiveExp
  rw [hn,show noise _ (cutVector D j) w = _ from hw.symm,real_inner_comm (tiltDirection D)]
  unfold tiltDirection
  rw [← planar_log_normalizer D,forwardMotion,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left]
  ring_nf

/-- A single tilted shared path recentered at integer j has the independent two-sided drifted path law, at all rational times s ≥ -j.
In particular one can apply any measurable cutoff involving all these
observations, not only exponentially weighted linear functionals. -/
theorem map_cutMotion (D : PlanarBlock) (j : ℕ) :
    (tiltedNoiseLaw (timeBasis BlockPlane) (cutVector D j)).map (cutMotion D j) =
      (twoPathLaw BlockPlane).map (cutSample D j) := by
  let I := CutTimes j × Fin 2
  let T (i : I) := (i.1.val:ℝ)
  let e (i : I) := axisP i.2
  let h (i : I) := increment ((j:ℝ)+T i) (j:ℝ) (e i)
  let l (i : I) := increment (max (-T i) 0) 0 (e i)
  let r (i : I) := increment (max (T i) 0) 0 (e i)
  let P := tiltedNoiseLaw (timeBasis BlockPlane) (cutVector D j)
  let Q := twoPathLaw BlockPlane
  let Φ := centredProbes (timeBasis BlockPlane) (cutVector D j) h
  let Ψ := twoHalfProbes (timeBasis BlockPlane) l r
  let lift (z : I → ℝ) (s : CutTimes j) : BlockPlane :=
    toLp 2 (fun i => z (s,i)) + cutOffset D s.val
  have ml : Measurable lift := by
    refine measurable_pi_iff.mpr fun s => Measurable.add ?_ measurable_const
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (s,i))
  have hmap : P.map Φ = Q.map Ψ :=
    paired_probe_law (timeBasis BlockPlane) (cutVector D j) h l r fun i k =>
      joint_increment_gram j (T i) (T k) (by positivity)
        (cut_time_nonneg _ _) (cut_time_nonneg _ _) (e i) (e k)
  have hp : ∀ᵐ w ∂P, ∀ i : I,
      ⟪motion ((j:ℝ)+T i) w-motion (j:ℝ) w,e i⟫_ℝ = noise (timeBasis BlockPlane) (h i) w :=
    (withDensity_absolutelyContinuous _ _).ae_le <| ae_all_iff.mpr fun i =>
      inner_motion_sub _ _ _
  have hq1 : ∀ᵐ w ∂Q, ∀ i : I, ⟪motion (max (-(T i)) 0) w.1,e i⟫_ℝ =
      noise (timeBasis BlockPlane) (l i) w.1 := by
    exact (Measure.quasiMeasurePreserving_fst (μ:=bridgeProb BlockPlane) (ν:=bridgeProb BlockPlane)).ae
      (show ∀ᵐ x ∂bridgeProb BlockPlane, ∀ i : I, ⟪motion (max (-(T i)) 0) x,e i⟫_ℝ =
          noise (timeBasis BlockPlane) (l i) x from ae_all_iff.mpr fun i => by
        simpa only [motion_zero,sub_zero] using inner_motion_sub (max (-(T i)) 0) 0 (e i))
  have hq2 : ∀ᵐ w ∂Q, ∀ i : I, ⟪motion (max (T i) 0) w.2,e i⟫_ℝ =
      noise (timeBasis BlockPlane) (r i) w.2 := by
    exact (Measure.quasiMeasurePreserving_snd (μ:=bridgeProb BlockPlane) (ν:=bridgeProb BlockPlane)).ae
      (show ∀ᵐ x ∂bridgeProb BlockPlane, ∀ i : I, ⟪motion (max (T i) 0) x,e i⟫_ℝ =
          noise (timeBasis BlockPlane) (r i) x from ae_all_iff.mpr fun i => by
        simpa only [motion_zero,sub_zero] using inner_motion_sub (max (T i) 0) 0 (e i))
  have ap : cutMotion D j =ᵐ[P] lift ∘ Φ := by
    filter_upwards [hp] with w hw
    funext s
    ext i
    have hi := hw (s,i)
    have hg := shift_gram j (s.val:ℝ) (Nat.cast_nonneg j) (cut_time_nonneg j s)
      (tiltDirection D) (axisP i)
    change ⟪_,axisP i⟫_ℝ = _ at hi
    rw [proj_axis] at hi hg
    change (forwardMotion D ((j:ℝ)+(s.val:ℝ)) w - forwardMotion D j w) i =
      (noise _ (h (s,i)) w-⟪cutVector D j,h (s,i)⟫_ℝ) + cutOffset D s.val i
    rw [show ⟪cutVector D j,h (s,i)⟫_ℝ = _ from hg,← hi,cut_offset_formula]
    simp only [forwardMotion,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have aq : cutSample D j =ᵐ[Q] lift ∘ Ψ := by
    filter_upwards [hq1,hq2] with w hp' hf'
    funext s
    ext i
    have hL := hp' (s,i)
    have hR := hf' (s,i)
    change ⟪_,axisP i⟫_ℝ = _ at hL hR
    rw [proj_axis] at hL hR
    change value D.q (-D.h) s.val w i =
      (noise _ (l (s,i)) w.1+noise _ (r (s,i)) w.2) + cutOffset D s.val i
    rw [← hL,← hR]
    by_cases hs : s.val < 0
    · have hs' : (s.val:ℝ) ≤ 0 := by exact_mod_cast hs.le
      simp [T,value,cutOffset,hs,max_eq_left (neg_nonneg.mpr hs'),max_eq_right hs']
    · have hs' : 0 ≤ (s.val:ℝ) := by exact_mod_cast le_of_not_gt hs
      simp [T,value,cutOffset,hs,max_eq_right (neg_nonpos.mpr hs'),max_eq_left hs']
  rw [Measure.map_congr ap,Measure.map_congr aq,← Measure.map_map ml (measurable_centredProbes _ _ _),
    ← Measure.map_map ml (measurable_twoHalfProbes _ _ _),hmap]

end HearingTetrahedra.GermFormula.BlockAmplitude
