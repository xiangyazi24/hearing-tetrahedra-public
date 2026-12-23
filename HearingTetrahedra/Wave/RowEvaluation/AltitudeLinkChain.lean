import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkLimit
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkFrame
import HearingTetrahedra.Wave.RowEvaluation.RetracedRay

/-!
# The vertex row without ties as an isolated closed ray

The chain at the apex has the cap gap first, then gaps whose images multiply to the mirror of the
base face. The
geometric data and the conditions on it are collected in `ApexChain`. From them the conditions of
the general theorem for an isolated closed ray are proved, with the circle integral of the row.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The geometric data of the chain at the apex. -/
structure ApexChain (r : ℕ) where
  /-- The placement of the cap gap. -/
  edge : Point ≃ᵃⁱ[ℝ] Point
  /-- The models of the later gaps. -/
  model : Fin (r + 1) → WaveModel
  /-- Their placements. -/
  place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point
  /-- The chosen images. -/
  image : (j : Fin (r + 1)) → (model j).images.Element
  /-- The delays of the later gaps. -/
  delay : Fin (r + 1) → ℝ
  /-- The delay of the cap gap. -/
  firstDelay : ℝ
  /-- The places of the marks after the cap gap; the last one is the base point. -/
  center : Fin (r + 2) → Point
  /-- The base point. -/
  base : Point
  /-- The frame at the base point. -/
  frame : OrthonormalBasis (Fin 3) ℝ Point
  /-- The reflection in the base face. -/
  mirror : Point ≃ᵃⁱ[ℝ] Point
  /-- The azimuth of the orbit in the wedge. -/
  azimuth : ℝ
  /-- The component of the unit direction along the active edge. -/
  axial : ℝ
  /-- The distance of the base point from the vertex. -/
  start : ℝ
  /-- The distance of the first mark from the vertex. -/
  reach : ℝ

namespace ApexChain

/-- The conditions on the data for a row and the length `L`. -/
structure Fits {r : ℕ} (D : ApexChain r) (row : Row) (L : ℝ) : Prop where
  /-- The row is the vertex row. -/
  owner : row.owner = .apex
  /-- The azimuth is inside the wedge. -/
  azimuth_mem : D.azimuth ∈ Ioo 0 row.key.angle
  /-- The azimuth is less than a right angle. -/
  azimuth_lt : |D.azimuth| < Real.pi / 2
  /-- The frozen value of the row. -/
  value : row.fixed.value = row.key.wedge (Real.tan D.azimuth)
  /-- The frozen angle is not a pole. -/
  regular : row.key.den (Real.tan D.azimuth) ≠ 0
  /-- The axial component is positive. -/
  axial_pos : 0 < D.axial
  /-- The direction is a unit vector. -/
  unit : D.axial ^ 2 + row.key.Q ^ 2 = 1
  /-- The base point is not the vertex. -/
  start_pos : 0 < D.start
  /-- The first mark is not the vertex. -/
  reach_pos : 0 < D.reach
  /-- The frame of the section. -/
  frame_eq : MirrorFrame (cutPlace D.edge) D.azimuth D.azimuth D.axial row.key.Q 0 row.key.Q
    D.start (L - D.start) D.frame D.base (apexTurn D.edge D.mirror)
  /-- The base point in the coordinates of the wedge. -/
  at_base : D.edge D.base = azimuthParts D.azimuth (D.start * row.key.Q) 0 (D.start * D.axial)
  /-- The first mark in the coordinates of the wedge. -/
  at_mark : D.edge (D.center 0) =
    azimuthParts D.azimuth (D.reach * row.key.Q) 0 (D.reach * D.axial)
  /-- The delay of the cap gap. -/
  first_eq : D.firstDelay = D.start + D.reach
  /-- The later delays are positive. -/
  delay_pos : ∀ j, 0 < D.delay j
  /-- The delays add to the length. -/
  total : D.firstDelay + ∑ j, D.delay j = L
  /-- The ray returns to the base point. -/
  returns : D.center (Fin.last (r + 1)) = D.base
  /-- The product of the images is the reflection in the base face. -/
  turn_eq : ∀ z, pathMotion (r + 1) D.model D.place D.image z = D.mirror z
  /-- The sign of one mirror. -/
  sign : pathSign D.model D.image = -1
  /-- The later gaps are clear for directions near the axis direction of the orbit. -/
  clear : ∀ (s : ℝ → ℝ) (T : ℝ), SmoothCosineBelow s T → D.axial ^ 2 < T → T < 1 →
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ PathClear (Metric.closedBall (![D.axial, 0, 0] : Dir) ρ) R D.base (r + 1)
      D.model D.place D.image D.delay D.center (edgeDir D.edge s D.azimuth)
      (capShift D.edge s D.azimuth)

variable {r : ℕ} {D : ApexChain r} {row : Row} {L : ℝ}

/-- The data of the vertex row as an isolated closed ray. -/
def sectionLink (D : ApexChain r) (row : Row) (s : ℝ → ℝ) (b : Dir → ℝ)
    (χ : Plane × ℝ → Dir) (J : Plane × ℝ → ℂ) (Ψ ζ : Plane × ℝ → ℝ) (ε : ℝ) : SectionLink r where
  first := (WaveModel.edgeProduct row.key.angle).modes D.edge
  firstDelay := D.firstDelay
  model := D.model
  place := D.place
  image := D.image
  delay := D.delay
  center := D.center
  base := D.base
  frame := D.frame
  dir := edgeDir D.edge s D.azimuth
  shift := capShift D.edge s D.azimuth
  density := fun d => -twoDensity row.key.nu D.azimuth D.azimuth b d
  turn := D.mirror
  chart := χ
  jacobian := J
  length := Ψ
  slope := ζ
  radius := ε

/-- The point with no azimuthal part, in the plane orthogonal to the edge. -/
private theorem planePart_azimuthParts (χ ρ z : ℝ) :
    planePart (azimuthParts χ ρ 0 z) = (ρ : ℂ) * Complex.exp ((χ : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [planePart, azimuthParts, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- **The vertex row is an isolated closed ray** in the general sense, with the circle integral of
the row. -/
theorem Fits.exists_sectionLink (h : D.Fits row L) (hL : 0 < L) (regular : ModelsRegular) :
    ∃ E : SectionLink r, E.Fits L (fun χ k => rowCircle χ L row k) ∧
      E.first = (WaveModel.edgeProduct row.key.angle).modes D.edge ∧
      E.firstDelay = D.firstDelay ∧ E.model = D.model ∧ E.place = D.place ∧ E.delay = D.delay ∧
      E.center = D.center ∧ E.base = D.base ∧ E.frame = D.frame := by
  set a := D.axial with ha
  set φ := D.azimuth with hφ
  have hQ := row.key.Qpos
  have ha1 : a ^ 2 < 1 := by nlinarith [h.unit]
  let T := (a ^ 2 + 1) / 2
  have haT : a ^ 2 < T := by simp only [T]; linarith
  have hT1 : T < 1 := by simp only [T]; linarith
  obtain ⟨s, hs⟩ := exists_smoothCosineBelow (T := T) (lt_of_le_of_lt (sq_nonneg a) haT) hT1
  have hν0 : Real.cos (row.key.nu * (φ - φ)) ≠ Real.cos (Real.pi * row.key.nu) := by
    have h3 := den_zero_ne row.key
    rw [Key.den, Real.arctan_zero, mul_zero, Real.cos_zero] at h3
    rw [sub_self, mul_zero, Real.cos_zero]
    exact sub_ne_zero.mp h3
  have hb0 := abs_lt.mp h.azimuth_lt
  have hν1 : Real.cos (row.key.nu * (φ + φ)) ≠ Real.cos (Real.pi * row.key.nu) := by
    have h3 := h.regular
    rw [Key.den, Real.arctan_tan hb0.1 hb0.2] at h3
    have h4 : row.key.nu * (φ + φ) = 2 * row.key.nu * φ := by ring
    rw [h4]
    exact sub_ne_zero.mp h3
  -- the two marks in the coordinates of the wedge
  have hsum : 0 < D.start + D.reach := add_pos h.start_pos h.reach_pos
  have hx2 : 0 < D.edge (D.center 0) 2 := by
    rw [h.at_mark]
    exact mul_pos h.reach_pos h.axial_pos
  have hy2 : 0 < D.edge D.base 2 := by
    rw [h.at_base]
    exact mul_pos h.start_pos h.axial_pos
  have hz : D.edge (D.center 0) 2 + D.edge D.base 2 = (D.reach + D.start) * a := by
    rw [h.at_mark, h.at_base]
    change D.reach * a + D.start * a = _
    ring
  have hℓ : D.firstDelay = Real.sqrt ((D.reach * row.key.Q + D.start * row.key.Q) ^ 2 +
      (D.edge (D.center 0) 2 + D.edge D.base 2) ^ 2) := by
    have h1 : (D.reach * row.key.Q + D.start * row.key.Q) ^ 2 + ((D.reach + D.start) * a) ^ 2 =
        (D.start + D.reach) ^ 2 := by
      linear_combination (D.start + D.reach) ^ 2 * h.unit
    rw [hz, h1, Real.sqrt_sq hsum.le, h.first_eq]
  have haz : (D.edge (D.center 0) 2 + D.edge D.base 2) / D.firstDelay = a := by
    rw [hz, h.first_eq, add_comm D.reach, mul_div_cancel_left₀ _ hsum.ne']
  have hfront := exists_hasFront_capEdge (T := T) regular
    (β := row.key.angle) ⟨row.key.anglePos, row.key.angleLt⟩ h.azimuth_mem hν0 hν1
    (mul_pos h.reach_pos hQ) (mul_pos h.start_pos hQ) (x₀ := D.edge (D.center 0))
    (y₀ := D.edge D.base) (by rw [h.at_mark, planePart_azimuthParts])
    (by rw [h.at_base, planePart_azimuthParts]) hx2 hy2 (ℓ := D.firstDelay) hℓ D.edge hs
    (by rw [haz]; exact haT)
  rw [haz] at hfront
  simp only [AffineIsometryEquiv.symm_apply_apply] at hfront
  obtain ⟨ε₁, hε₁, hfront⟩ := hfront
  -- the density and the chart
  have hc : MirrorConstants a row.key.Q 0 row.key.Q := ⟨hQ, hQ, by ring, h.unit⟩
  obtain ⟨ε₂, hε₂, hdens⟩ := hc.exists_twoDensity hν0 hν1
  obtain ⟨ρ₃, hρ₃, hsection⟩ := exists_sectionData_apex h.frame_eq hQ h.unit haT hT1 hs
    (by rw [add_sub_cancel]; exact hL.ne')
  obtain ⟨ρc, R, hρc, hR, hclear⟩ := h.clear s T hs haT hT1
  have hnear : ∀ᶠ d : Dir in 𝓝 ![a, 0, 0], d 0 ^ 2 + d 1 ^ 2 < T := by
    have hcont : Continuous fun d : Dir => d 0 ^ 2 + d 1 ^ 2 := by fun_prop
    refine hcont.continuousAt.eventually_lt_const ?_
    simpa using haT
  obtain ⟨ε₄, hε₄, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨b, hb, _, hbs, rb, hrb, hb1⟩ := exists_cutoff (![a, 0, 0] : Dir)
    (lt_min hε₁ (lt_min hε₂ (lt_min hρ₃ (lt_min hρc hε₄))))
  have hb1' : b =ᶠ[𝓝 ![a, 0, 0]] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (![a, 0, 0] : Dir) hrb] with d hd
    exact hb1 d hd
  obtain ⟨hq, hqs⟩ := hdens b hb (hbs.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hsupp : tsupport (fun d => -twoDensity row.key.nu φ φ b d) ⊆
      Metric.ball (![a, 0, 0] : Dir) (min ε₁ (min ε₂ (min ρ₃ (min ρc ε₄)))) := by
    have h1 : tsupport (fun d => -twoDensity row.key.nu φ φ b d) =
        tsupport (twoDensity row.key.nu φ φ b) := by
      simp only [tsupport, Function.support_fun_neg]
    rw [h1]
    exact hqs.trans hbs
  have hsmall (r : ℝ) (hr : min ε₁ (min ε₂ (min ρ₃ (min ρc ε₄))) ≤ r) :
      tsupport (fun d => -twoDensity row.key.nu φ φ b d) ⊆
        Metric.closedBall (![a, 0, 0] : Dir) r :=
    hsupp.trans ((Metric.ball_subset_ball hr).trans Metric.ball_subset_closedBall)
  have h3 : min ε₁ (min ε₂ (min ρ₃ (min ρc ε₄))) ≤ ρ₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : min ε₁ (min ε₂ (min ρ₃ (min ρc ε₄))) ≤ ρc :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : min ε₁ (min ε₂ (min ρ₃ (min ρc ε₄))) ≤ ε₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨χ, J, Ψ, ζ, ε, hdata, hcl⟩ := hsection _ hq.neg (hsmall _ h3)
  have hcl' : ∀ u : ℝ, |u| < ε → χ (0, u) = mirrorClosed a row.key.Q 0 row.key.Q u ∧
      Ψ (0, u) = L * Real.sqrt (1 - u ^ 2) ∧
      J (0, u) = (((row.key.Q * Real.sqrt (1 - u ^ 2) - a * 0 * u / row.key.Q) ^ 2 /
        (2 * row.key.Q * (1 - u ^ 2)) : ℝ) : ℂ) ∧
      ⟪pullDir D.mirror (edgeDir D.edge s φ) (mirrorClosed a row.key.Q 0 row.key.Q u),
        D.frame 0⟫ = Real.sqrt (1 - u ^ 2) := by
    intro u hu
    obtain ⟨c1, c2, c3, c4⟩ := hcl u hu
    rw [add_sub_cancel] at c2
    exact ⟨c1, c2, c3, c4⟩
  obtain ⟨δ₀, hδ₀, hlimit⟩ := exists_apex_limit h.owner h.unit h.azimuth_lt h.value hL hb hb1'
    hdata.radius hcl'
  obtain ⟨ρ₁, hρ₁, t₁, ht₁, hone₁⟩ := exists_window D.firstDelay hε₁
  obtain ⟨δ₁, hδ₁, hfront'⟩ := hfront ρ₁ hρ₁ b hb
    (hbs.trans (Metric.ball_subset_ball (min_le_left _ _))) hb1'
  have hrad (j : Fin 3) : ContDiff ℝ ∞ fun d : Dir => s (d 0 ^ 2 + d j ^ 2) :=
    hs.1.comp (by fun_prop)
  have hout : ContDiff ℝ ∞ (rayOut s φ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((hrad 1).mul contDiff_const).sub (by fun_prop)
    · exact ((hrad 1).mul contDiff_const).add (by fun_prop)
    · exact contDiff_apply ℝ ℝ 0
  refine ⟨D.sectionLink row s b χ J Ψ ζ ε, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { regular := regular (.edgeProduct row.key.angle)
        ⟨row.key.anglePos, row.key.angleLt⟩ _
      front := ⟨ρ₁, contDiff_infty.mpr hρ₁.smooth, hρ₁.compact, ⟨t₁, ht₁, hone₁⟩, δ₁, hδ₁,
        hfront'⟩
      clear := ⟨R, hR, hclear.mono (hsmall _ h4) le_rfl⟩
      dir_smooth := D.edge.linearIsometryEquiv.symm.contDiff.comp hout
      shift_smooth := contDiff_capShift D.edge hs.1 φ
      unit := fun d₀ hd₀ => by
        have h6 : d₀ ∈ Metric.ball (![a, 0, 0] : Dir) ε₄ :=
          Metric.ball_subset_ball h5 (hsupp hd₀)
        filter_upwards [Metric.isOpen_ball.mem_nhds h6] with d hd
        change ‖D.edge.linearIsometryEquiv.symm (rayOut s φ d)‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        exact norm_rayOut_below hs hT1 φ (hball d hd)
      returns := h.returns
      turn_eq := h.turn_eq
      first_pos := by
        change 0 < D.firstDelay
        rw [h.first_eq]
        exact hsum
      delay_pos := h.delay_pos
      total := h.total
      chart_data := hdata
      limit := ⟨δ₀, hδ₀, fun β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc hχc => by
        have h6 := hlimit β hβ hβs hβ1 ρ hρ hρ1 γ hγ χc hχc
        have hsign : pathSign D.model D.image = -1 := h.sign
        refine (congrArg RapidDecay (funext fun k => ?_)).mpr h6
        rw [SectionLink.sectionIntegral]
        change pathSign D.model D.image * _ - _ = _
        rw [hsign]
        rfl⟩ }

/-- **The trace near the vertex ray without ties.** If the chain data fit the row, the local
models are those of the tetrahedron and the ray is the only one of the carrier, then the trace
near the carrier is the circle integral of the row up to rapid decay: there is no glide term and
no pure oscillation. -/
theorem Fits.evaluation {v : Fin 4 → Point} (h : D.Fits row L) (hv : AffineIndependent ℝ v)
    (hL : 0 < L) (forbidden : ForbiddenTrace) (comparison : LocalComparison)
    (regular : ModelsRegular) {K : Set Path} {O : DirectedOrbit v L}
    (hm : HasLinkModels v (r := r) (Fin.cons D.base D.center)
      (linkDelay D.firstDelay D.delay)
      (linkModels (.edgeProduct row.key.angle) D.model) (linkPlaces D.edge D.place))
    (cover : OrbitCover K fun _ : Unit => O) (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε)
    (hbase : O.path 0 = D.base) (hdir : O.dir = D.frame 0)
    (hy : ∀ l, D.center l.castSucc = O.path (lateTime L D.delay l))
    (hplace : ∀ y ∈ rays v L, y 0 = O.path 0 →
      (∀ l, y (lateTime L D.delay l) = O.path (lateTime L D.delay l)) → y = O.path)
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ →
      ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε → ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η →
        ∀ A : MarkedPoint m → ℝ, Selects v L K θ A → RapidDecay fun k =>
          dirichletTrace B (fun z => A z * θ z.2) k - rowCircle χ L row k := by
  obtain ⟨E, hE, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_sectionLink hL regular
  have hsum : ∑ l, D.delay l < L := by
    linarith [h.total, h.first_eq, h.start_pos, h.reach_pos]
  have hread : OrbitRead B O D.delay fun χ k => rowCircle χ L row k := by
    have hm' : HasLinkModels v E.markCenter (linkDelay E.firstDelay E.delay)
        (linkModels (.edgeProduct row.key.angle) E.model) (linkPlaces D.edge E.place) := by
      rw [SectionLink.markCenter, h2, h3, h4, h5, h6, h7]
      exact hm
    have := hE.orbitRead hv comparison regular (W₀ := .edgeProduct row.key.angle) (e₀ := D.edge)
      ⟨row.key.anglePos, row.key.angleLt⟩ h1 hm' (O := O) (by rw [h7]; exact hbase)
      (by rw [h8]; exact hdir) (by rw [h5, h6]; exact hy) B
    rwa [h5] at this
  have h9 := carrier_of_reads cover forbidden hv B hL hiso (q := fun _ => r)
    (a := fun _ => D.delay) (fun _ => h.delay_pos) (fun _ => hsum) (fun _ => hplace)
    (target := fun _ χ k => rowCircle χ L row k) fun _ => hread
  simpa using h9

end ApexChain

end HearingTetrahedra.Wave.RowEvaluation
