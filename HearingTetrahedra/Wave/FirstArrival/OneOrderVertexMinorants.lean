import HearingTetrahedra.Wave.FirstArrival.OneOrderMinorant
import Mathlib.Topology.Sion
import HearingTetrahedra.FirstActive.ProductEndpoint.Bounds

/-!
# Completeness of finite vertex certificates

On each closed face chart the perimeter equals a maximum of a bilinear payoff over three closed
unit balls. Taking the saddle point on the *actual* compact convex edge-times-faces cell
produces a minorant realizing its minimum. No generic-position or leg-positivity hypothesis is
required.
-/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open HearingTetrahedra.FirstActive HearingTetrahedra.WedgeBounds
open NormedSpace
open scoped RealInnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.FirstArrival

private def carrierFace (v : Face → Point) (i : Face) : Set Point :=
  {x | Inside v x ∧ i ∈ faces v x}

private theorem carrierFace_convex (v : Face → Point) (i : Face) :
    Convex ℝ (carrierFace v i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, mem_faces.mpr ?_⟩
  · intro j
    rw [bary_affine_comb v j hab]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · rw [bary_affine_comb v i hab, mem_faces.mp hx.2, mem_faces.mp hy.2]
    ring

private def markedCell (v : Face → Point) (a b c d : Face) : Set Triple :=
  (carrierFace v a ∩ carrierFace v b) ×ˢ (carrierFace v c ×ˢ carrierFace v d)

private def dualCell : Set Triple :=
  Metric.closedBall (0 : Point) 1 ×ˢ
    (Metric.closedBall (0 : Point) 1 ×ˢ Metric.closedBall (0 : Point) 1)

-- The expanded scalar form keeps separate affinity transparent to the elaborator.
private def payoff (x u : Triple) : ℝ :=
  (⟪u.1,x.1⟫ - ⟪u.1,x.2.1⟫) +
  (⟪u.2.1,x.2.1⟫ - ⟪u.2.1,x.2.2⟫) +
  (⟪u.2.2,x.2.2⟫ - ⟪u.2.2,x.1⟫)

private theorem payoff_left (x y u : Triple) (a b : ℝ) :
    payoff (a • x + b • y) u = a * payoff x u + b * payoff y u := by
  rcases x with ⟨x₁,x₂,x₃⟩
  rcases y with ⟨y₁,y₂,y₃⟩
  simp [payoff,inner_add_right,real_inner_smul_right]; ring

private theorem payoff_right (x u v : Triple) (a b : ℝ) :
    payoff x (a • u + b • v) = a * payoff x u + b * payoff x v := by
  rcases u with ⟨p,q,r⟩
  rcases v with ⟨P,Q,R⟩
  simp [payoff,inner_add_left,real_inner_smul_left]; ring

private theorem payoff_levels (x u : Triple) :
    payoff x u =
      ⟪u.1-u.2.2,x.1⟫ + ⟪u.2.1-u.1,x.2.1⟫ + ⟪u.2.2-u.2.1,x.2.2⟫ := by
  simp only [payoff,inner_sub_left]
  ring

private theorem payoff_legs (x u : Triple) :
    payoff x u =
      ⟪u.1,x.1-x.2.1⟫ + ⟪u.2.1,x.2.1-x.2.2⟫ + ⟪u.2.2,x.2.2-x.1⟫ := by
  simp only [payoff,inner_sub_right]

private theorem normalize_unit_bound (x : Point) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize_eq_one_iff.mpr hx).le

private theorem normalize_reads_norm (x : Point) : ⟪normalize x,x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [(norm_pos_iff.mpr hx).ne']

private def response (x : Triple) : Triple :=
  (normalize (x.1-x.2.1), normalize (x.2.1-x.2.2), normalize (x.2.2-x.1))

private theorem response_mem (x : Triple) : response x ∈ dualCell := by
  refine ⟨?_,?_,?_⟩ <;>
    simpa only [response,Metric.mem_closedBall,dist_zero_right] using normalize_unit_bound _

private theorem response_value (x : Triple) :
    payoff x (response x) = trianglePerimeter x := by
  rw [payoff_legs]
  simp only [response,normalize_reads_norm,trianglePerimeter,dist_eq_norm]

/-- Necessity of a finite certificate on each physical marked chart. The hypothesis is that the proposed value is a lower bound on this chart. In particular the competitors' certificates need not be guessed. -/
theorem chartMinorant_exists_of_lower {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (hf : Four a b c d) {L : ℝ}
    (lower : ∀ x y z : Point, MarkedTriangle v a b c d x y z →
      L ≤ trianglePerimeter (x,y,z)) : Nonempty (ChartMinorant v a b c d L) := by
  let K := markedCell v a b c d
  let U := dualCell
  have faceV {i j : Face} (hij : i ≠ j) : v j ∈ carrierFace v i :=
    ⟨inside_vertex hv _,mem_faces_vertex_of_ne hv hij⟩
  have neK : K.Nonempty :=
    ⟨(v c,v a,v a), ⟨faceV hf.ac, faceV hf.bc⟩, faceV hf.ac.symm, faceV hf.ad.symm⟩
  have cvK : Convex ℝ K :=
    ((carrierFace_convex v a).inter (carrierFace_convex v b)).prod
      ((carrierFace_convex v c).prod (carrierFace_convex v d))
  have cp (i : Face) : IsCompact (carrierFace v i) := isCompact_inside_mem_face hv i
  have cpK : IsCompact K :=
    ((cp a).inter_right (cp b).isClosed).prod ((cp c).prod (cp d))
  have cvB : Convex ℝ (Metric.closedBall (0 : Point) 1) := convex_closedBall _ _
  have cvU : Convex ℝ U := cvB.prod (cvB.prod cvB)
  have cpB : IsCompact (Metric.closedBall (0 : Point) 1) := isCompact_closedBall _ _
  have cpU : IsCompact U := cpB.prod (cpB.prod cpB)
  have neU : U.Nonempty := ⟨_,response_mem (0 : Triple)⟩
  have contX (u : Triple) : Continuous (fun x : Triple => payoff x u) := by
    unfold payoff
    fun_prop
  have contU (x : Triple) : Continuous (payoff x) := by
    unfold payoff
    fun_prop
  have cvX (u : Triple) : ConvexOn ℝ K (fun x => payoff x u) := by
    refine ⟨cvK,?_⟩
    intro x hx y hy a b ha hb hab
    exact (payoff_left x y u a b).le
  have ccU (x : Triple) : ConcaveOn ℝ U (payoff x) := by
    refine ⟨cvU,?_⟩
    intro p hp q hq a b ha hb hab
    exact (payoff_right x p q a b).ge
  obtain ⟨x,hx,u,hu,hsp⟩ := Sion.exists_isSaddlePointOn
    (f := payoff) neK cvK cpK (fun u _ => (contX u).continuousOn.lowerSemicontinuousOn)
    (fun u _ => (cvX u).quasiconvexOn) cvU neU cpU
    (fun x _ => (contU x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (ccU x).quasiconcaveOn)
  change x.1 ∈ carrierFace v a ∩ carrierFace v b ∧
    x.2.1 ∈ carrierFace v c ∧ x.2.2 ∈ carrierFace v d at hx
  change u.1 ∈ Metric.closedBall (0 : Point) 1 ∧
    u.2.1 ∈ Metric.closedBall (0 : Point) 1 ∧ u.2.2 ∈ Metric.closedBall (0 : Point) 1 at hu
  have hmu : MarkedTriangle v a b c d x.1 x.2.1 x.2.2 :=
    ⟨hf,hx.1.1.1,hx.2.1.1,hx.2.2.1,hx.1.1.2,hx.1.2.2,hx.2.1.2,hx.2.2.2⟩
  have hval : trianglePerimeter x ≤ payoff x u := by
    rw [← response_value]
    exact hsp x hx _ (response_mem x)
  refine ⟨⟨u.1,u.2.1,u.2.2,?_,?_,?_,
    ⟪u.1-u.2.2,x.1⟫,⟪u.2.1-u.1,x.2.1⟫,⟪u.2.2-u.2.1,x.2.2⟫,
    (lower _ _ _ hmu).trans (hval.trans (payoff_levels x u).le),?_,?_,?_⟩⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hu.1
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hu.2.1
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hu.2.2
  · intro i hia hib
    have hxi : (v i,x.2.1,x.2.2) ∈ K := ⟨⟨faceV hia.symm,faceV hib.symm⟩,hx.2⟩
    have h := hsp _ hxi u hu
    simp only [payoff_levels] at h
    linarith
  · intro i hic
    have hxi : (x.1,v i,x.2.2) ∈ K := ⟨hx.1,faceV hic.symm,hx.2.2⟩
    have h := hsp _ hxi u hu
    simp only [payoff_levels] at h
    linarith
  · intro i hid
    have hxi : (x.1,x.2.1,v i) ∈ K := ⟨hx.1,hx.2.1,faceV hid.symm⟩
    have h := hsp _ hxi u hu
    simp only [payoff_levels] at h
    linarith

end HearingTetrahedra.Wave.FirstArrival
