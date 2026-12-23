import HearingTetrahedra.CumulativeOrders.LiftedLens
import HearingTetrahedra.CumulativeOrders.AlternatingRows

/-! # Two minimum-radius comparisons for the third cumulative order
Positive-radius certificates are used at a maximizing weight, not at an arbitrary containing
ball. -/
noncomputable section
namespace HearingTetrahedra.CumulativeOrders.PlanarComparison
open TetraGram ContactTypes AlternatingRows
open scoped BigOperators RealInnerProductSpace

/-- Mean of the alternating row as an affine function of the insertion. -/
theorem mean_alt (Z X Y : Point) (w : Fin 4 → ℝ) :
    mean (alt Z X Y) w =
      ((w 1+w 2) • X+w 3 • Z) - (w 2+w 3) • Y := by
  simp [mean,alt,Fin.sum_univ_four]
  module

/-- The exact affine functional for the variance. Its spatial coefficient is
in the original plane, so it does not see the orthogonal residual of Y. -/
theorem variance_lift (Z X : Point) (w : Fin 4 → ℝ) :
    ∃ d D c, D∈plane X Z ∧ ∀ Y : Point, variance (alt Z X Y) w = lin d D c Y (‖Y‖^2) := by
  let M := (w 1+w 2) • X+w 3 • Z
  let B := w 2 • X+w 3 • Z
  let h := w 2+w 3
  let D := (2:ℝ) • (h • M - B)
  let d := (w 1+w 2)*‖X‖^2+w 3*‖Z‖^2-‖M‖^2
  obtain ⟨hx,hz⟩ := generators_mem X Z
  have hM : M∈plane X Z := (plane X Z).add_mem ((plane X Z).smul_mem _ hx) ((plane X Z).smul_mem _ hz)
  have hB : B∈plane X Z := (plane X Z).add_mem ((plane X Z).smul_mem _ hx) ((plane X Z).smul_mem _ hz)
  refine ⟨d,D,h*(1-h),(plane X Z).smul_mem _ ((plane X Z).sub_mem ((plane X Z).smul_mem _ hM) hB),?_⟩
  intro Y
  have h1 : ⟪Y,M⟫=⟪M,Y⟫ := real_inner_comm _ _
  have h2 : ⟪Y,B⟫ = w 2*⟪X,Y⟫ + w 3*⟪Z,Y⟫ := by
    rw [real_inner_comm]; simp only [B, inner_add_left, real_inner_smul_left]
  rw [variance,mean_alt]
  change (∑ i, w i*‖alt Z X Y i‖^2) - ‖M-h • Y‖^2 = lin d D (h*(1-h)) Y (‖Y‖^2)
  rw [Fin.sum_univ_four]
  change (w 0*‖(0:Point)‖^2+w 1*‖X‖^2+w 2*‖X-Y‖^2+w 3*‖Z-Y‖^2)-‖M-h • Y‖^2 =
    lin d D (h*(1-h)) Y (‖Y‖^2)
  simp only [lin,d,D,inner_sub_right,real_inner_smul_right,h1,h2,norm_zero,zero_pow (by decide : 2≠0),mul_zero,
    norm_sub_sq_real, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  dsimp only [h]
  ring

/-- The physical endpoint tests are exactly the boundary inequalities in the lens. -/
theorem disks_of_lens {K : Submodule ℝ Point} {Z O u : Point} {r : ℝ}
    (h0 : ‖(0:Point)-O‖=r) (hz : ‖Z-O‖=r)
    (h : inLens K Z O u (‖u‖^2)) : ‖u-O‖≤r ∧ ‖(Z-u)-O‖≤r := by
  have hOr : ‖O‖=r := by simpa using h0
  have h' : ‖(Z-u)-O‖=‖u-(Z-O)‖ := by rw [← norm_neg (u-(Z-O))]; congr 1; module
  rw [h']
  constructor
  · have e := norm_sub_sq_real u O
    nlinarith only [e,h.2.2.1,congrArg (fun x : ℝ => x^2) hOr,norm_nonneg (u-O),(show 0≤r by rw [← hOr]; exact norm_nonneg _)]
  · have e := norm_sub_sq_real u (Z-O)
    nlinarith only [e,h.2.2.2,congrArg (fun x : ℝ => x^2) hz,norm_nonneg (u-(Z-O)),(show 0≤r by rw [← hz]; exact norm_nonneg _)]

/-- On insertions, projection into the common plane preserves both
linear slacks and makes the epigraph inequality strict off the plane. -/
theorem insertion_lens {X Z O Y : Point} {r : ℝ}
    (ho : O∈plane X Z) (h0 : ‖(0:Point)-O‖=r) (hz : ‖Z-O‖=r)
    (hy : ‖Y-O‖≤r) (hzy : ‖(Z-Y)-O‖≤r) (hny : Y∉plane X Z) :
    ∃ u : Point, inLens (plane X Z) Z O u (‖Y‖^2) ∧ ‖u‖^2<‖Y‖^2 ∧
      ∀ D∈plane X Z, ⟪u,D⟫=⟪Y,D⟫ := by
  let K := plane X Z
  let u := K.starProjection Y
  have hu : u∈K := K.starProjection_apply_mem Y
  have ort (D : Point) (hD : D∈K) : ⟪u,D⟫=⟪Y,D⟫ := by
    have e := Submodule.starProjection_inner_eq_zero (K:=K) Y D hD
    change ⟪Y-u,D⟫=0 at e
    rw [inner_sub_left] at e
    linarith
  have hu' : Y-u≠0 := by
    intro he
    apply hny
    rw [sub_eq_zero.mp he]
    exact hu
  have hnorm : ⟪Y,u⟫=‖u‖^2 := (ort u hu).symm.trans (real_inner_self_eq_norm_sq u)
  have hg : ‖u‖^2<‖Y‖^2 := by
    have h := norm_sub_sq_real Y u
    rw [hnorm] at h
    nlinarith only [h,sq_pos_of_pos (norm_pos_iff.mpr hu')]
  have hOr : ‖O‖=r := by simpa using h0
  have h' : ‖Y-(Z-O)‖≤r := by
    have e : Y-(Z-O) = -((Z-Y)-O) := by module
    rwa [e,norm_neg]
  have left := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have right := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [norm_sub_sq_real,hOr] at left
  rw [norm_sub_sq_real,hz] at right
  refine ⟨u,⟨hu,hg.le,?_,?_⟩,hg,ort⟩
  · rw [ort O ho]; linarith
  · rw [ort _ (K.sub_mem (generators_mem X Z).2 ho)]; linarith

/-- Uniqueness of the two plane coordinates of a vector. -/
theorem coordinates_unique {Z X Y : Point} (hi : AffineIndependent ℝ (![0,X,Z,Y] : Fin 4 → Point))
    {a b c d : ℝ} (h : a • X+b • Z=c • X+d • Z) : a=c ∧ b=d := by
  have he : (a-c) • X+(b-d) • Z+(0:ℝ) • Y=0 := by
    calc _ = (a • X+b • Z)-(c • X+d • Z) := by module
         _ = 0 := sub_eq_zero.mpr h
  have hh := independent_coeff hi _ _ _ he
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2.1⟩

/-- Maximizing support certificates attain the variance value radius squared. -/
theorem radius_sq {p : Fin 4 → Point} (s : Row p) : variance p s.weight=s.radius^2 := by
  have he (i : Fin 4) : s.weight i * ‖p i-mean p s.weight‖^2=s.weight i*s.radius^2 := by
    rcases eq_or_lt_of_le (s.simplex.1 i) with hz|hp
    · simp [← hz]
    · rw [s.touches i hp]
  simpa [he,← Finset.sum_mul,s.simplex.2] using parallel_axis p s.weight s.simplex (mean p s.weight)

/-- If the middle coordinate of the pinned center is not one half, the true
minimum of the alternating row is strictly smaller than the pin radius. -/
theorem alternating_lt {X Z Y O : Point} {r R b c : ℝ}
    (hi : AffineIndependent ℝ (![0,X,Z,Y] : Fin 4 → Point))
    (ho : O=b • X+c • Z) (hb : b≠1/2)
    (h0 : ‖(0:Point)-O‖=r) (hx : ‖X-O‖≤r) (hz : ‖Z-O‖=r)
    (hy : ‖Y-O‖≤r) (hc : ‖(Z-Y)-O‖≤r)
    (hr : MinimumRadius (cumulativeOrders Z X Y 2) R) : R<r := by
  obtain ⟨zn,yn⟩ := strict_plane hi
  have hO : O∈plane X Z := ⟨b,c,ho⟩
  have hOr : ‖O‖=r := by simpa using h0
  have hr0 : 0≤r := (show 0≤r by rw [← hOr]; exact norm_nonneg _)
  have eqz : 2*⟪Z,O⟫=‖Z‖^2 := by
    have hh := norm_sub_sq_real Z O
    rw [hz,hOr] at hh; linarith
  have eqzc : 2*⟪Z,Z-O⟫=‖Z‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq]; linarith
  obtain ⟨s⟩ := row_exists (alt Z X Y)
  have hR : R=s.radius := hr.unique s.minimum
  let w := s.weight
  obtain ⟨d,D,k,hD,formula⟩ := variance_lift Z X w
  have disk (p : Point) (hp : inLens (plane X Z) Z O p (‖p‖^2)) : lin d D k p (‖p‖^2) ≤ r^2 := by
    obtain ⟨h1,h2⟩ := disks_of_lens h0 hz hp
    rw [← formula]
    exact planar_bound hp.1 h0.le hx hz.le h1 h2 s.simplex
  obtain ⟨u,hL,hg,ort⟩ := insertion_lens hO h0 hz hy hc yn
  have ev : lin d D k u (‖Y‖^2)=R^2 := by
    calc _ = lin d D k Y (‖Y‖^2) := by simp only [lin,ort D hD]
         _ = variance (alt Z X Y) w := (formula Y).symm
         _ = R^2 := by rw [hR]; exact radius_sq s
  have hm := physical_lens_bound (generators_mem X Z).2 zn eqz disk hL
  rw [ev] at hm
  by_contra! hfail
  have heq : R^2=r^2 := le_antisymm hm (pow_le_pow_left₀ hr0 hfail 2)
  have peak := physical_peak (generators_mem X Z).2 zn eqz disk hL hg (ev.trans heq)
  have E₀ : variance (alt Z X 0) w = r^2 := by
    rw [formula]; exact peak 0 (Submodule.zero_mem _) (by simp) (by simp)
  have E₁ : variance (alt Z X Z) w = r^2 := by
    rw [formula]; exact peak Z (generators_mem X Z).2 eqz eqzc
  have ball₀ : Encloses (alt Z X 0) O r := by
    intro i
    fin_cases i
    · exact h0.le
    · exact hx
    · simpa [alt] using hx
    · simpa [alt] using hz.le
  have ball₁ : Encloses (alt Z X Z) (X-O) r := by
    intro i
    fin_cases i
    · change ‖0-(X-O)‖≤r
      rw [show 0-(X-O)=-(X-O) by module, norm_neg]
      exact hx
    · change ‖X-(X-O)‖≤r
      rw [show X-(X-O)=O by module]
      exact hOr.le
    · change ‖(X-Z)-(X-O)‖≤r
      rw [show (X-Z)-(X-O)=-(Z-O) by module,norm_neg]; exact hz.le
    · change ‖(Z-Z)-(X-O)‖≤r
      rw [sub_self]
      change ‖0-(X-O)‖≤r
      rw [show 0-(X-O)=-(X-O) by module, norm_neg]
      exact hx
  have m0 := mean_at_peak _ s.simplex O r ball₀ E₀
  have m1 := mean_at_peak _ s.simplex (X-O) r ball₁ E₁
  rw [mean_alt,smul_zero,sub_zero] at m0
  rw [mean_alt] at m1
  have coords₀ := coordinates_unique hi (m0.trans ho)
  have reflected : (1-(w 1+w 2)) • X + w 2 • Z = b • X+c • Z := by
    rw [← ho]
    calc _ = X-(((w 1+w 2) • X+w 3 • Z)-(w 2+w 3) • Z) := by module
         _ = O := by rw [m1]; module
  have coords₁ := coordinates_unique hi reflected
  apply hb
  linarith [coords₀.1,coords₁.1] -- b=(w₁+w₂) and b=1-(w₁+w₂)

/-- The physical midpoint data have zero middle coordinate. -/
theorem diameter_comparison : FourDiameterComparison := by
  intro Z X Y R hn hi hx hy hm
  let O := (1/2:ℝ) • Z
  have h0 : ‖(0:Point)-O‖=1/2 := by
    norm_num [O,norm_smul,Real.norm_eq_abs,hn]
  have hz : ‖Z-O‖=1/2 := by
    rw [show Z-O=(1/2:ℝ) • Z by dsimp [O]; module, norm_smul,Real.norm_eq_abs,hn]
    norm_num
  have hc : ‖(Z-Y)-O‖≤1/2 := by
    have e : (Z-Y)-O=-(Y-O) := by dsimp [O]; module
    rw [e,norm_neg]; exact hy
  exact alternating_lt (b:=0) (c:=1/2) hi (by simp [O]) (by norm_num) h0 hx hz hy hc hm

/-- Squaring the centered positive-triangle balance gives the strict
middle-weight bound without angle guards or a positive fourth weight. -/
theorem positive_middle {Z X O : Point} {r a b c : ℝ}
    (hz' : Z≠0) (ha : 0<a) (hc : 0<c) (hs : a+b+c=1)
    (hO : O=b • X+c • Z) (h0 : ‖(0:Point)-O‖=r)
    (hx : ‖X-O‖=r) (hz : ‖Z-O‖=r) : b<1/2 := by
  have hOr : ‖O‖=r := by simpa using h0
  have eqz : 2*⟪O,Z⟫=‖Z‖^2 := by
    have e := norm_sub_sq_real Z O
    rw [hz,hOr,real_inner_comm O Z] at e
    linarith
  have ident : b • (X-O)=(a+c) • O-c • Z := by
    have ee : a+c=1-b := by linarith
    rw [ee,hO]; module
  have sq := congrArg (fun v : Point => ‖v‖^2) ident
  change ‖b • (X-O)‖^2=‖(a+c) • O-c • Z‖^2 at sq
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right] at sq
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx, hOr] at sq
  have hi : b^2*r^2=(a+c)^2*r^2-a*c*‖Z‖^2 := by
    nlinarith only [sq,congrArg (fun v : ℝ => ((a+c)*c)*v) eqz]
  exact middle_lt_half _ _ _ _ _ ha hc (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz')) hs hi

/-- The alternating minimum is strictly smaller than the original three-point
positive minimum, including when both complementary insertions touch. -/
theorem triangle_comparison : FourTriangleComparison := by
  intro Z X Y O r R hi hp hy hc hm
  obtain ⟨ht,w,hw,hs,hO⟩ := hp
  have hsum : w 0+w 1+w 2=1 := by simpa only [Fin.sum_univ_three] using hs
  have hO' : O=w 1 • X+w 2 • Z := by simpa [Fin.sum_univ_three] using hO.symm
  have hlt := positive_middle (strict_plane hi).1 (hw 0) (hw 2) hsum hO'
    (ht 0) (ht 1) (ht 2)
  exact alternating_lt hi hO' hlt.ne (ht 0) (ht 1).le (ht 2) hy hc hm

end HearingTetrahedra.CumulativeOrders.PlanarComparison
