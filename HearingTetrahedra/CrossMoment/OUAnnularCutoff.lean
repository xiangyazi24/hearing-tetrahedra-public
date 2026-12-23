import HearingTetrahedra.CrossMoment.OUWedgeGenerator
import HearingTetrahedra.CrossMoment.OUKilledDyadic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Bounded smooth cutoffs for the annular wedge guard

The cutoff agrees with the eigenmode on a neighborhood of the closed
annular sector, including the open rays. Neither a global polar smoothness
claim at the apex nor a mesh-independent bound over shrinking annuli is used.
-/
noncomputable section
namespace HearingTetrahedra.CrossMoment.OUAnnularCutoff
open Set Filter Metric Function OUStopped OUPolynomial OUAngularLine OUWedgeGenerator
open scoped Manifold ContDiff Topology BigOperators

/-- Closed Euclidean annulus intersected with the two closed physical
half-spaces, in the same x₀,x₁ convention as the killed kernel. -/
def guard (θ a b : ℝ) : Set Plane :=
  {x | a ≤ ‖coord x‖} ∩ ({x | ‖coord x‖ ≤ b} ∩
    ({x | 0 ≤ x 0} ∩ {x | 0 ≤ Real.sin θ*x 1-Real.cos θ*x 0}))

private theorem coordSmooth : ContDiff ℝ 3 coord := by
  unfold coord
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 2))).mul contDiff_const)

private theorem guard_closed (θ a b : ℝ) : IsClosed (guard θ a b) :=
  (isClosed_le continuous_const coordSmooth.continuous.norm).inter
    ((isClosed_le coordSmooth.continuous.norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le continuous_const (by fun_prop))))

private theorem sup_norm_le (x : Plane) : ‖x‖ ≤ ‖coord x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (coord x)
  · simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (coord x)

theorem guard_compact (θ a b : ℝ) : IsCompact (guard θ a b) := by
  apply (isCompact_closedBall (0:Plane) b).of_isClosed_subset (guard_closed θ a b)
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (sup_norm_le x).trans hx.2.1

theorem guard_subset_chart {θ a b : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (ha : 0 < a) :
    guard θ a b ⊆ chart := by
  intro x hx
  have hn : coord x ≠ 0 := norm_pos_iff.mp (ha.trans_le hx.1)
  apply Complex.mem_slitPlane_iff.mpr
  by_cases h0 : x 0=0
  · left
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ hπ
    have h : 0 ≤ Real.sin θ*x 1 := by simpa [h0] using hx.2.2.2
    have hx1 : 0 ≤ x 1 := nonneg_of_mul_nonneg_right h hs
    have hn1 : x 1 ≠ 0 := by intro e; apply hn; simp [coord,h0,e]
    simpa only [coord_re] using lt_of_le_of_ne hx1 (Ne.symm hn1)
  · right; simpa only [coord_im] using h0

private theorem chartOpen : IsOpen chart := Complex.isOpen_slitPlane.preimage coordSmooth.continuous

private theorem mode_at (m : ℝ) (j : ℕ) {x : Plane} (hx : x ∈ chart) :
    ContDiffAt ℝ 3 (mode m j) x := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z^(m:ℂ)) (coord x) := analyticAt_id.cpow analyticAt_const hx
  have hc : ContDiffAt ℝ 3 (fun z : ℂ => z^(m:ℂ)) (coord x) :=
    (ha.contDiffAt (n:=3)).restrict_scalars ℝ
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x (hc.comp x coordSmooth.contDiffAt)
  have hr : ContDiff ℝ 3 radiusVar := by unfold radiusVar; fun_prop
  have hp : ContDiff ℝ 3 (fun u : ℝ => (eigenpoly m j).eval u) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using ((eigenpoly m j).contDiff_aeval (𝕜:=ℝ) 3)
  exact hi.mul (hp.comp hr).contDiffAt

/-- A single global test, made by multiplying the mode by a smooth
[0,1]-valued cutoff; the physical germ is unaltered near all of K. -/
structure CutoffData (K : Set Plane) (m : ℝ) (j : ℕ) (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  compact : HasCompactSupport f
  agrees : ∀ x ∈ K, f =ᶠ[𝓝 x] mode m j
  dominated : ∀ x, |f x| ≤ |mode m j x|

theorem exists_cutoff {K : Set Plane} (hK : IsCompact K) (hs : K ⊆ chart) (m : ℝ) (j : ℕ) :
    ∃ f : Plane → ℝ, CutoffData K m j f := by
  obtain ⟨r,_,hball⟩ := hK.isBounded.subset_ball_lt 0 (0:Plane)
  let U := chart ∩ ball (0:Plane) r
  have oU : IsOpen U := chartOpen.inter isOpen_ball
  have KU : K ⊆ U := fun x hx => ⟨hs hx,hball hx⟩
  have dis : Disjoint Uᶜ K := Set.disjoint_left.mpr fun x hx hk => hx (KU hk)
  obtain ⟨c,hzero,hone,cr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ,Plane))
    oU.isClosed_compl hK.isClosed dis (n:=3)
  let f := fun y : Plane => c y * mode m j y
  have cs : ContDiff ℝ 3 (fun x => c x) := contMDiff_iff_contDiff.mp c.contMDiff
  have locallyZero {x : Plane} (hx : x ∉ U) : f =ᶠ[𝓝 x] (0 : Plane → ℝ) := by
    filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [f,hy]
  refine ⟨f,⟨?_,?_,?_,?_⟩⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact cs.contDiffAt.mul (mode_at m j hx.1)
    · exact contDiffAt_const.congr_of_eventuallyEq (locallyZero hx)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) r)
    intro x hx
    by_contra no
    have nx : x ∉ U := fun h => no (ball_subset_closedBall h.2)
    exact hx ((locallyZero nx).self_of_nhds)
  · intro x hx
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [f,hy]
  · intro x
    have h := cr x
    simpa only [f,abs_mul,abs_of_nonneg h.1,one_mul] using
      mul_le_mul_of_nonneg_right h.2 (abs_nonneg (mode m j x))

/-- The live set is open. The larger closed annular guard is used only
for agreement, compactness and derivative bounds; it does not change killing. -/
def live (θ a b : ℝ) : Set Plane := OUKilledDyadic.wedge θ ∩
    {x | a < ‖coord x‖ ∧ ‖coord x‖ < b}

theorem live_subset_guard (θ a b : ℝ) : live θ a b ⊆ guard θ a b := by
  intro x hx
  exact ⟨hx.2.1.le,hx.2.2.le,hx.1.1.le,hx.1.2.le⟩

private theorem cutoff_test {K : Set Plane} {m : ℝ} {j : ℕ} {f : Plane → ℝ}
    (A : CutoffData K m j f) : Test f := by
  obtain ⟨C,hC⟩ := A.smooth.continuous.bounded_above_of_compact_support A.compact
  exact ⟨A.smooth.continuous.measurable,max C 0,le_max_right _ _,fun x => by
    simpa only [Real.norm_eq_abs] using (hC x).trans (le_max_left C 0)⟩

private theorem contraction_cont {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous (fun x => |f x| + |driftPair x (gradient f x)| +
      |radialHessian x (hessian f x)| + |traceHessian (hessian f x)|) := by
  have d := hf.continuous_fderiv (by norm_num)
  have df : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have dd := df.continuous_fderiv (by norm_num)
  have g (i : Fin 2) : Continuous (fun x => gradient f x i) := d.clm_apply continuous_const
  have h (i j : Fin 2) : Continuous (fun x => hessian f x i j) :=
    (dd.clm_apply continuous_const).clm_apply continuous_const
  unfold driftPair radialHessian traceHessian
  fun_prop

/-- All constants are finite for each fixed annulus. They may depend on
its two radii and are not used uniformly when the radii tend to 0 and ∞. -/
theorem annular_data {θ a b : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (ha : 0 < a)
    (m : ℝ) (j : ℕ) :
    ∃ (f : Plane → ℝ) (L M : ℝ), CutoffData (guard θ a b) m j f ∧ Test f ∧
      0 ≤ L ∧ 0 ≤ M ∧ GuardJets (live θ a b) (m+2*(j:ℝ)) (max b 0) L M f
        (gradient f) (hessian f) := by
  let K := guard θ a b
  have kc : IsCompact K := guard_compact θ a b
  have ks : K ⊆ chart := guard_subset_chart hθ hπ ha
  obtain ⟨f,F⟩ := exists_cutoff kc ks m j
  obtain ⟨C,hC⟩ := (F.smooth.continuous_iteratedFDeriv (m:=3) (by norm_num)).bounded_above_of_compact_support
    (F.compact.iteratedFDeriv (𝕜:=ℝ) 3)
  let E := fun x => |f x| + |driftPair x (gradient f x)| +
    |radialHessian x (hessian f x)| + |traceHessian (hessian f x)|
  obtain ⟨M,hM⟩ := kc.exists_bound_of_continuousOn (f:=E) (contraction_cont F.smooth).continuousOn
  have big (x : Plane) (hx : x ∈ K) : E x ≤ max M 0 := by
    have e : |E x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx
    exact (le_abs_self _).trans (e.trans (le_max_left _ _))
  have each (x : Plane) (hx : x ∈ live θ a b) :
      |f x| ≤ max M 0 ∧ |driftPair x (gradient f x)| ≤ max M 0 ∧
      |radialHessian x (hessian f x)| ≤ max M 0 ∧ |traceHessian (hessian f x)| ≤ max M 0 := by
    have q := big x (live_subset_guard θ a b hx)
    dsimp only [E] at q
    have q1 := abs_nonneg (f x)
    have q2 := abs_nonneg (driftPair x (gradient f x))
    have q3 := abs_nonneg (radialHessian x (hessian f x))
    have q4 := abs_nonneg (traceHessian (hessian f x))
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨f,max C 0/6,max M 0,F,cutoff_test F,by positivity,le_max_right _ _,?_⟩
  apply guardJets_of_contDiff F.smooth (le_max_right C 0)
    (fun y => (hC y).trans (le_max_left _ _))
  · intro x hx i
    have hb := (live_subset_guard θ a b hx).2.1
    exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans
      ((sup_norm_le x).trans (hb.trans (le_max_left _ _)))
  · exact fun x hx => (each x hx).1
  · exact fun x hx => (each x hx).2.1
  · exact fun x hx => (each x hx).2.2.1
  · exact fun x hx => (each x hx).2.2.2
  · intro x hx
    have kx := live_subset_guard θ a b hx
    exact cutoff_generator F.smooth m j (ks kx) (F.agrees x kx)

end HearingTetrahedra.CrossMoment.OUAnnularCutoff
