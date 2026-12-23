import HearingTetrahedra.CrossMoment.BridgeChainDensity
import HearingTetrahedra.CrossMoment.OUClockProduct

noncomputable section
open Set
namespace HearingTetrahedra.CrossMoment.OUBridgeGauge
open OUBridge OUClockProduct OUGaussianKernel

/-- Brownian fractional time at an OU exponential time. -/
def fraction (c a : ℝ) := (a^2-1)/(c^2-1)
/-- Positive scalar taking the OU position to the constant-mean bridge chart. -/
def dilation (c a : ℝ) := a/scale c (fraction c a)
/-- Unnormalized time on the final constant-mean bridge. -/
def duration (c a : ℝ) := loopTime c * clock c (fraction c a)
/-- Position rescaling is on both Cartesian coordinates. -/
def position (c a : ℝ) (x : Plane) : Plane := fun i ↦ dilation c a*x i
/-- Endpoint gauge after spatial rescaling. -/
def gauge (c a : ℝ) (x : Plane) := potential c (fraction c a,position c a x)

private theorem den_pos {c : ℝ} (hc : 1 < c) : 0 < c^2-1 := by
  nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < c+1 by linarith)]

theorem fraction_mem {c a : ℝ} (hc : 1 < c) (h1 : 1 ≤ a) (ha : a ≤ c) :
    fraction c a ∈ Icc (0:ℝ) 1 := by
  unfold fraction
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ a+1 by linarith)])
      (den_pos hc).le
  · apply (div_le_iff₀ (den_pos hc)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ c+a by linarith)]

private theorem fraction_lt {c a b : ℝ} (hc : 1 < c) (ha : 1 ≤ a) (hab : a < b) :
    fraction c a < fraction c b := by
  unfold fraction
  apply (div_lt_div_iff_of_pos_right (den_pos hc)).2
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < a+b by linarith)]

theorem dilation_pos {c a : ℝ} (hc : 1 < c) (h1 : 1 ≤ a) (ha : a ≤ c) :
    0 < dilation c a := div_pos (zero_lt_one.trans_le h1)
      (scale_pos (zero_lt_one.trans hc) (fraction_mem hc h1 ha))

private theorem expanded {a b : ℝ} (ha : 0 < a) (hab : a < b) (x y : Plane) :
    density (a/b) x y = b^2 * planarDensity ((b^2-a^2)/2)
      (OUGaussianKernel.sq (fun i ↦ b*y i-a*x i)) := by
  have hb := ha.trans hab
  have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (add_pos ha hb)]
  have hv : 1-(a/b)^2 = (b^2-a^2)/b^2 := by field_simp [hb.ne']
  have hsq : OUGaussianKernel.sq (fun i ↦ b*y i-a*x i) = b^2 * OUGaussianKernel.sq (fun i ↦ y i-(a/b)*x i) := by
    unfold OUGaussianKernel.sq
    simp only [Fin.sum_univ_two]
    field_simp [hb.ne']
  unfold density normal planarDensity
  rw [hv,hsq,show -OUGaussianKernel.sq (fun i ↦ y i-a/b*x i)/(2*((b^2-a^2)/b^2)) =
      -(b^2*OUGaussianKernel.sq (fun i ↦ y i-a/b*x i))/(4*((b^2-a^2)/2)) by
    field_simp [hb.ne',hd.ne']
    rw [show (fun i => (y i*b - a*x i)/b) = (fun i => (b*y i - a*x i)/b) from by
      funext i; ring]
    ring]
  field_simp [hb.ne',hd.ne',Real.pi_pos.ne']; ring

/-- One OU kernel factor. Its spatial Jacobian belongs to the
new vertex, never the old one. -/
theorem segment {c a b : ℝ} (hc : 1 < c) (h1 : 1 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (x y : Plane) : density (a/b) x y = dilation c b ^ 2 *
      (BridgeChainDensity.heat (duration c b-duration c a) (position c a x) (position c b y) *
        (gauge c b y/gauge c a x)) := by
  have hu := fraction_mem hc h1 (hab.le.trans hbc)
  have hv := fraction_mem hc (h1.trans hab.le) hbc
  have hsA := scale_pos (zero_lt_one.trans hc) hu
  have hsB := scale_pos (zero_lt_one.trans hc) hv
  have hs (d : ℝ) (p : Plane) (hd : scale c (fraction c d) ≠ 0) (i : Fin 2) :
      scale c (fraction c d)*position c d p i = d*p i := by
    unfold position dilation
    field_simp [hd]
  have hdt : brownTime c*(fraction c b-fraction c a) = (b^2-a^2)/2 := by
    unfold fraction brownTime
    field_simp [(den_pos hc).ne']; ring
  let A : Point := (fraction c a,position c a x)
  let D : Point := (fraction c b,position c b y)
  have h := step_ratio hc A D hu hv (fraction_lt hc h1 hab)
  have hraw : rawStep c A D = planarDensity ((b^2-a^2)/2) (OUGaussianKernel.sq (fun i ↦ b*y i-a*x i)) *
      (scale c (fraction c b))^2 := by
    dsimp only [A,D,rawStep]
    simp only [hdt,hs b y hsB.ne',hs a x hsA.ne']
  have hloop : loopStep c A D = BridgeChainDensity.heat (duration c b-duration c a)
      (position c a x) (position c b y) := by
    dsimp only [A,D,loopStep,BridgeChainDensity.heat,duration]
    rw [mul_sub]
  rw [hraw,hloop] at h
  change _ = dilation c b ^ 2 * (_ * (potential c D/potential c A))
  rw [← h,expanded (zero_lt_one.trans_le h1) hab]
  unfold dilation
  field_simp [hsB.ne']

/-- The endpoint Jacobians are both one; the potential ratio is the only
surviving factor on a return. -/
theorem endpoints {c : ℝ} (hc : 1 < c) (x : Plane) :
    dilation c 1 = 1 ∧ dilation c c = 1 ∧ duration c 1 = 0 ∧ duration c c = loopTime c ∧
    gauge c c x / gauge c 1 x = c*Real.exp (-(c-1)^2*OUGaussianKernel.sq x/(4*brownTime c)) := by
  have h0 : fraction c 1 = 0 := by simp [fraction]
  have hC : fraction c c = 1 := div_self (den_pos hc).ne'
  have hc0 := (zero_lt_one.trans hc).ne'
  have d0 : dilation c 1 = 1 := by simp [dilation,h0,scale]
  have dC : dilation c c = 1 := by simp [dilation,hC,scale,hc0]
  refine ⟨d0,dC,?_,?_,?_⟩
  · simp [duration,h0,clock]
  · simp [duration,hC,clock,scale,hc0]
  · have p (a : ℝ) (h : dilation c a = 1) : position c a x = x := by
      funext i; simp [position,h]
    simpa only [gauge,p 1 d0,p c dC,h0,hC] using closed_ratio hc x

/-- The OU subinterval parameter s→exp s gives the contraction
appearing in the dyadic killed kernel. -/
theorem exponential_contraction (s r : ℝ) :
    Real.exp (-(r-s)) = Real.exp s / Real.exp r := by
  rw [← Real.exp_sub,show -(r-s) = s-r by ring]

end HearingTetrahedra.CrossMoment.OUBridgeGauge
