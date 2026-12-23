import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkChart
import HearingTetrahedra.Wave.RowEvaluation.ClosedPhase

/-!
# The section data of one directed two-mirror orbit

The front kernel of a placed wedge has two azimuths: the outgoing ray leaves at `ψ` and the
incoming ray arrives at `φ`. A frame at a point of the orbit, matched with the motion which
unfolds the two mirrors, turns the phase of the closed path into the phase used by the base
integral: affine in the position, with transverse frequencies the two developed differences.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A smooth function that agrees with `√(1 - t)` for `|t| < T`. -/
def SmoothCosineBelow (s : ℝ → ℝ) (T : ℝ) : Prop :=
  ContDiff ℝ ∞ s ∧ ∀ t : ℝ, |t| < T → s t = Real.sqrt (1 - t)

/-- There is a smooth function that agrees with the square root below any bound under one. -/
theorem exists_smoothCosineBelow {T : ℝ} (hT0 : 0 < T) (hT : T < 1) :
    ∃ s : ℝ → ℝ, SmoothCosineBelow s T := by
  let β : ContDiffBump (0 : ℝ) := ⟨T, (1 + T) / 2, hT0, by linarith⟩
  refine ⟨fun t => β t * Real.sqrt (1 - t), contDiff_iff_contDiffAt.mpr fun t => ?_,
    fun t ht => ?_⟩
  · by_cases ht : t < 1
    · exact β.contDiff.contDiffAt.mul (ContDiffAt.sqrt (by fun_prop) (by linarith))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : Ioi ((1 + T) / 2 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds (by linarith [not_lt.mp ht])
      filter_upwards [h1] with v hv
      have h2 : β v = 0 := β.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (le_of_lt hv).trans (le_abs_self v))
      rw [h2, zero_mul]
  · have h1 : β t = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact ht.le)
    beta_reduce
    rw [h1, one_mul]

/-- The part of the phase which does not depend on the later position, for the outgoing azimuth
`ψ` and the incoming azimuth `φ`. -/
def twoShift (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (ψ φ : ℝ) (p : Point × Dir) : ℝ :=
  ⟪rayOut s ψ p.2, e 0⟫ + ⟪rayIn s φ p.2, e p.1⟫

/-- The phase of a placed wedge with two azimuths. -/
theorem dirPhase_two (e : Point ≃ᵃⁱ[ℝ] Point) (s : ℝ → ℝ) (ψ φ : ℝ) (y z : Point) (d : Dir) :
    dirPhase (edgeDir e s ψ) (twoShift e s ψ φ) y z d =
      ⟪rayOut s ψ d, e y⟫ + ⟪rayIn s φ d, e z⟫ := by
  have h1 : e y = e.linearIsometryEquiv y + e 0 := by simpa using e.map_vadd 0 y
  have h2 : ⟪e.linearIsometryEquiv.symm (rayOut s ψ d), y⟫ =
      ⟪rayOut s ψ d, e.linearIsometryEquiv y⟫ := by
    rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [dirPhase, edgeDir, twoShift, h2, h1, inner_add_right]
  ring

/-- The data with two azimuths are smooth. -/
theorem contDiff_two (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (ψ φ : ℝ) :
    ContDiff ℝ ∞ (edgeDir e s ψ) ∧ ContDiff ℝ ∞ (twoShift e s ψ φ) := by
  have hr (j : Fin 3) : ContDiff ℝ ∞ fun d : Dir => s (d 0 ^ 2 + d j ^ 2) := hs.comp (by fun_prop)
  have hout : ContDiff ℝ ∞ (rayOut s ψ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((hr 1).mul contDiff_const).sub (by fun_prop)
    · exact ((hr 1).mul contDiff_const).add (by fun_prop)
    · exact contDiff_apply ℝ ℝ 0
  have hin : ContDiff ℝ ∞ (rayIn s φ) := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact ((hr 2).mul contDiff_const).sub (by fun_prop)
    · exact ((hr 2).mul contDiff_const).add (by fun_prop)
    · exact (contDiff_apply ℝ ℝ 0).neg
  have he : ContDiff ℝ ∞ e := by
    have h4 : (e : Point → Point) = fun z => e.linearIsometryEquiv z + e 0 := by
      funext z
      simpa using e.map_vadd 0 z
    rw [h4]
    exact e.linearIsometryEquiv.contDiff.add contDiff_const
  exact ⟨e.linearIsometryEquiv.symm.contDiff.comp hout,
    ((hout.comp contDiff_snd).inner ℝ contDiff_const).add
      ((hin.comp contDiff_snd).inner ℝ (he.comp contDiff_fst))⟩

/-- The outgoing direction is a unit vector below the bound of the cosine. -/
theorem norm_rayOut_below {s : ℝ → ℝ} {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (φ : ℝ)
    {d : Dir} (hd : d 0 ^ 2 + d 1 ^ 2 < T) : ‖rayOut s φ d‖ = 1 := by
  have h0 : 0 ≤ d 0 ^ 2 + d 1 ^ 2 := by positivity
  have h1 : s (d 0 ^ 2 + d 1 ^ 2) ^ 2 = 1 - (d 0 ^ 2 + d 1 ^ 2) := by
    rw [hs.2 _ (by rwa [abs_of_nonneg h0]), Real.sq_sqrt (by linarith)]
  have h2 : ‖rayOut s φ d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [rayOut, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (s (d 0 ^ 2 + d 1 ^ 2) ^ 2 + d 1 ^ 2) * Real.sin_sq_add_cos_sq φ + h1
  nlinarith [norm_nonneg (rayOut s φ d)]

/-- A vector has the coordinates `(ρ, α, z)` in the frame of the azimuth `ψ`. -/
def HasParts (ψ : ℝ) (x : Point) (ρ α z : ℝ) : Prop :=
  radialPart ψ x = ρ ∧ angularPart ψ x = α ∧ x 2 = z

/-- A frame at a point of the orbit, the placement of the wedge and the motion which unfolds the
two mirrors: the point is at the distance `X` from the edge along the incoming ray, its image at
the distance `Y` along the outgoing ray, and the frame vectors and their images are the columns
of the common-edge frames. -/
structure MirrorFrame (e : Point ≃ᵃⁱ[ℝ] Point) (ψ φ a b c d X Y : ℝ)
    (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point) (G : Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The point lies on the incoming ray. -/
  base : HasParts φ (e p₀) (X * d) 0 (-(X * a))
  /-- Its image lies on the outgoing ray. -/
  image : HasParts ψ (e (G p₀)) (Y * d) 0 (Y * a)
  /-- The first vector points along the orbit, seen from the incoming side. -/
  first : HasParts φ (e.linearIsometryEquiv (o 0)) (-d) 0 a
  /-- The second vector, seen from the incoming side. -/
  second : HasParts φ (e.linearIsometryEquiv (o 1)) (-(a * b) / d) (-(c / d)) (-b)
  /-- The third vector, seen from the incoming side. -/
  third : HasParts φ (e.linearIsometryEquiv (o 2)) (a * c / d) (-(b / d)) c
  /-- The image of the first vector. -/
  firstImage : HasParts ψ (e.linearIsometryEquiv (G.linearIsometryEquiv (o 0))) d 0 a
  /-- The image of the second vector. -/
  secondImage : HasParts ψ (e.linearIsometryEquiv (G.linearIsometryEquiv (o 1)))
    (-(a * b) / d) (c / d) b
  /-- The image of the third vector. -/
  thirdImage : HasParts ψ (e.linearIsometryEquiv (G.linearIsometryEquiv (o 2)))
    (-(a * c) / d) (-(b / d)) c

variable {e G : Point ≃ᵃⁱ[ℝ] Point} {ψ φ a b c d X Y T : ℝ}
  {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ : Point}

/-- An affine isometry on a translate. -/
private theorem apply_add (f : Point ≃ᵃⁱ[ℝ] Point) (p v : Point) :
    f (p + v) = f p + f.linearIsometryEquiv v := by
  simpa [add_comm] using f.map_vadd p v

/-- The phase of the closed path, in coordinates. -/
theorem MirrorFrame.phase (h : MirrorFrame e ψ φ a b c d X Y o p₀ G) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) (y : Plane) (t : ℝ) {v : Dir}
    (h1 : v 0 ^ 2 + v 1 ^ 2 < T) (h2 : v 0 ^ 2 + v 2 ^ 2 < T) :
    dirPhase (pullDir G (edgeDir e s ψ)) (pullShift G (edgeDir e s ψ) (twoShift e s ψ φ))
        (framePoint o p₀ (y, t)) (framePoint o p₀ (y, t)) v =
      y 0 * mirrorMatch a b c d v 0 + y 1 * mirrorMatch a b c d v 1 +
        t * (mirrorQ a d 1 v - mirrorQ a d 2 v) +
        (Y * mirrorQ a d 1 v + X * mirrorQ a d 2 v) := by
  have hr (j : Fin 3) (hj : v 0 ^ 2 + v j ^ 2 < T) : s (v 0 ^ 2 + v j ^ 2) = mirrorRad j v := by
    rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), mirrorRad, radialCosine, sub_sub]
  have hout : G (framePoint o p₀ (y, t)) = G p₀ + (t • G.linearIsometryEquiv (o 0) +
      (y 0 • G.linearIsometryEquiv (o 1) + y 1 • G.linearIsometryEquiv (o 2))) := by
    simp only [framePoint, apply_add, map_add, map_smul]
  have hin : framePoint o p₀ (y, t) = p₀ + (t • o 0 + (y 0 • o 1 + y 1 • o 2)) := rfl
  have eout : e (G (framePoint o p₀ (y, t))) = e (G p₀) +
      (t • e.linearIsometryEquiv (G.linearIsometryEquiv (o 0)) +
        (y 0 • e.linearIsometryEquiv (G.linearIsometryEquiv (o 1)) +
          y 1 • e.linearIsometryEquiv (G.linearIsometryEquiv (o 2)))) := by
    rw [hout]
    simp only [apply_add, map_add, map_smul]
  have ein : e (framePoint o p₀ (y, t)) = e p₀ + (t • e.linearIsometryEquiv (o 0) +
      (y 0 • e.linearIsometryEquiv (o 1) + y 1 • e.linearIsometryEquiv (o 2))) := by
    rw [hin]
    simp only [apply_add, map_add, map_smul]
  rw [← dirPhase_pull, dirPhase_two, inner_rayOut, inner_rayIn, hr 1 h1, hr 2 h2, eout, ein]
  obtain ⟨p1, p2, p3⟩ := parts_add_smul ψ (e (G p₀))
    (e.linearIsometryEquiv (G.linearIsometryEquiv (o 0)))
    (e.linearIsometryEquiv (G.linearIsometryEquiv (o 1)))
    (e.linearIsometryEquiv (G.linearIsometryEquiv (o 2))) t (y 0) (y 1)
  obtain ⟨q1, q2, q3⟩ := parts_add_smul φ (e p₀) (e.linearIsometryEquiv (o 0))
    (e.linearIsometryEquiv (o 1)) (e.linearIsometryEquiv (o 2)) t (y 0) (y 1)
  rw [p1, p2, p3, q1, q2, q3, h.image.1, h.image.2.1, h.image.2.2, h.firstImage.1,
    h.firstImage.2.1, h.firstImage.2.2, h.secondImage.1, h.secondImage.2.1, h.secondImage.2.2,
    h.thirdImage.1, h.thirdImage.2.1, h.thirdImage.2.2, h.base.1, h.base.2.1, h.base.2.2,
    h.first.1, h.first.2.1, h.first.2.2, h.second.1, h.second.2.1, h.second.2.2, h.third.1,
    h.third.2.1, h.third.2.2]
  simp only [mirrorMatch, mirrorH, mirrorU, mirrorComponent, mirrorQ, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The plane-and-line coordinates as a triple. -/
private def chartTriple (x : Plane × ℝ) : MirrorTriple := ![x.1 0, x.1 1, x.2]

private theorem contDiff_chartTriple : ContDiff ℝ ∞ chartTriple := by
  refine contDiff_pi.mpr fun i => ?_
  have h (j : Fin 2) : ContDiff ℝ ∞ fun x : Plane × ℝ => x.1 j :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp contDiff_fst
  fin_cases i
  · exact h 0
  · exact h 1
  · exact contDiff_snd

private theorem integral_chartTriple (f : MirrorTriple → ℂ) (hf : Integrable f) :
    ∫ z, f z = ∫ x : Plane × ℝ, f (chartTriple x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h1 : ∫ z, f z = ∫ p : ℝ × (Fin 2 → ℝ), f (e p) := (he.integral_comp' (g := f)).symm
  have h2 : Integrable fun p : ℝ × (Fin 2 → ℝ) => f (e p) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h4 : ∀ (u : ℝ) (w : Plane), e (u, (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm w) =
      chartTriple (w, u) := by
    intro u w
    funext i
    fin_cases i <;> rfl
  have h5 : MeasurePreserving (Prod.map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm (id : ℝ → ℝ))
      ((volume : Measure Plane).prod (volume : Measure ℝ))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) :=
    h3.prod (MeasurePreserving.id volume)
  have h6 : Integrable fun x : Plane × ℝ => f (chartTriple x) := by
    have h7 := h5.integrable_comp_of_integrable h2.swap
    refine h7.congr (ae_of_all _ fun x => ?_)
    exact congrArg f (h4 x.2 x.1)
  rw [h1, show (∫ p : ℝ × (Fin 2 → ℝ), f (e p)) = ∫ u : ℝ, ∫ w : Fin 2 → ℝ, f (e (u, w)) from
    integral_prod _ h2,
    show (∫ x : Plane × ℝ, f (chartTriple x)) = ∫ u : ℝ, ∫ w : Plane, f (chartTriple (w, u)) from
      integral_prod_symm _ h6]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine (h3.integral_comp' (g := fun w : Fin 2 → ℝ => f (e (u, w)))).symm.trans
    (integral_congr_ae (ae_of_all _ fun w => ?_))
  exact congrArg f (h4 u w)

/-- **The section data of a directed two-mirror orbit.** Every smooth density with small
support about the central direction `(a, 0, 0)` has the data needed by the base integral. The
chart passes through the closed directions, where the length of the path is `(X + Y)√(1 - u²)`
and the chart density is explicit. -/
theorem MirrorFrame.exists_sectionData (h : MirrorFrame e ψ φ a b c d X Y o p₀ G)
    (hc : MirrorConstants a b c d) (hT : a ^ 2 < T) (hT1 : T < 1) {s : ℝ → ℝ}
    (hs : SmoothCosineBelow s T) (hXY : X + Y ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Dir → ℂ, ContDiff ℝ ∞ q →
      tsupport q ⊆ Metric.closedBall (![a, 0, 0] : Dir) ρ →
      ∃ χ : Plane × ℝ → Dir, ∃ J : Plane × ℝ → ℂ, ∃ Ψ ζ : Plane × ℝ → ℝ, ∃ ε : ℝ,
        SectionData o p₀ (pullDir G (edgeDir e s ψ))
          (pullShift G (edgeDir e s ψ) (twoShift e s ψ φ)) q χ J Ψ ζ ε ∧
        ∀ u : ℝ, |u| < ε →
          χ (0, u) = mirrorClosed a b c d u ∧
          Ψ (0, u) = (X + Y) * Real.sqrt (1 - u ^ 2) ∧
          J (0, u) = (((d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 /
            (2 * b * (1 - u ^ 2)) : ℝ) : ℂ) ∧
          ⟪pullDir G (edgeDir e s ψ) (mirrorClosed a b c d u), o 0⟫ = Real.sqrt (1 - u ^ 2) := by
  obtain ⟨inv, ρ, hρ, hinv, hgood, hleft, hright, hinj, hlocal⟩ := hc.exists_inverse hT hT1
  refine ⟨ρ, hρ, fun q hq hqs => ?_⟩
  let U : Set MirrorTriple := Metric.closedBall ![a, 0, 0] ρ
  let F := mirrorMatch a b c d
  let χ : Plane × ℝ → Dir := fun x => inv (chartTriple x)
  let J₀ : MirrorTriple → ℝ := fun z => mirrorJac a b c d (inv z)
  let J : Plane × ℝ → ℂ := fun x => ((J₀ (chartTriple x) : ℝ) : ℂ)
  let Q : Fin 3 → Plane × ℝ → ℝ := fun j x => mirrorQ a d j (χ x)
  let Ψ : Plane × ℝ → ℝ := fun x => Y * Q 1 x + X * Q 2 x
  let ζ : Plane × ℝ → ℝ := fun x => Q 1 x - Q 2 x
  have hχ : ContDiff ℝ ∞ χ := hinv.comp contDiff_chartTriple
  have hrad (x : Plane × ℝ) := (hgood (chartTriple x)).rad hT1
  have hQ1 : ContDiff ℝ ∞ (Q 1) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (contDiffAt_mirrorQ a d 1 (hrad x).1).comp x hχ.contDiffAt
  have hQ2 : ContDiff ℝ ∞ (Q 2) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (contDiffAt_mirrorQ a d 2 (hrad x).2).comp x hχ.contDiffAt
  have hJ₀ : ContDiff ℝ ∞ J₀ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hg := hgood z
    have hr := hg.rad hT1
    have r1 := contDiffAt_mirrorRad 1 hr.1
    have r2 := contDiffAt_mirrorRad 2 hr.2
    have q1 := contDiffAt_mirrorQ a d 1 hr.1
    have q2 := contDiffAt_mirrorQ a d 2 hr.2
    have sl := contDiffAt_mirrorSlope a b c d hr.1 hr.2 hg.2.2.1.ne' hg.2.2.2.1.ne'
    have h1 : ContDiffAt ℝ ∞ (mirrorJac a b c d) (inv z) :=
      (r1.mul r2).div ((q1.mul q2).mul sl)
        (mul_ne_zero (mul_ne_zero hg.2.2.1.ne' hg.2.2.2.1.ne') hg.2.2.2.2.ne')
    exact h1.comp z hinv.contDiffAt
  have hJ : ContDiff ℝ ∞ J :=
    Complex.ofRealCLM.contDiff.comp (hJ₀.comp contDiff_chartTriple)
  have hqc : HasCompactSupport q :=
    (isCompact_closedBall (![a, 0, 0] : Dir) ρ).of_isClosed_subset (isClosed_tsupport q) hqs
  -- the preimage of the small ball of directions is compact
  have hFc : ContinuousOn F U := fun v hv =>
    (contDiffAt_mirrorMatch a b c d ((hleft v hv).2.rad hT1).1
      ((hleft v hv).2.rad hT1).2).continuousAt.continuousWithinAt
  let back : MirrorTriple → Plane × ℝ := fun z => (!₂[z 0, z 1], z 2)
  have hback : Continuous back := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      (continuous_apply 2)
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have hbackT : ∀ x, back (chartTriple x) = x := by
    intro x
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  have hK : IsCompact (back '' (F '' U)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hFc).image hback
  have hmem : ∀ x, χ x ∈ U → x ∈ back '' (F '' U) := fun x hx =>
    ⟨chartTriple x, ⟨χ x, hx, hright _ hx⟩, hbackT x⟩
  have hsupp : tsupport (fun x => J x * q (χ x)) ⊆ back '' (F '' U) := by
    refine closure_minimal (fun x hx => hmem x ?_) hK.isClosed
    exact hqs (subset_tsupport q (right_ne_zero_of_mul hx))
  have hcomp : HasCompactSupport fun x => J x * q (χ x) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp
  -- change of variables
  have hchange : ∀ f : Dir → ℂ, Continuous f → tsupport f ⊆ tsupport q →
      ∫ v, f v = ∫ x, J x * f (χ x) := by
    intro f hf hfs
    have hfU : ∀ v, f v ≠ 0 → v ∈ U := fun v hv => hqs (hfs (subset_tsupport f hv))
    let H : MirrorTriple → ℂ := fun z => ((J₀ z : ℝ) : ℂ) * f (inv z)
    have hHs : ∀ z, H z ≠ 0 → z ∈ F '' U := fun z hz => by
      have h1 := hfU _ (right_ne_zero_of_mul hz)
      exact ⟨inv z, h1, hright z h1⟩
    have hHc : Continuous H :=
      (Complex.continuous_ofReal.comp hJ₀.continuous).mul (hf.comp hinv.continuous)
    have hHi : Integrable H := by
      refine hHc.integrable_of_hasCompactSupport (HasCompactSupport.intro
        ((isCompact_closedBall _ _).image_of_continuousOn hFc) fun z hz => ?_)
      by_contra h1
      exact hz (hHs z h1)
    have h1 : ∫ x, J x * f (χ x) = ∫ z, H z := (integral_chartTriple H hHi).symm
    have hd : ∀ v ∈ U, HasFDerivWithinAt F (fderiv ℝ F v) U v := fun v hv =>
      ((contDiffAt_mirrorMatch a b c d ((hleft v hv).2.rad hT1).1
        ((hleft v hv).2.rad hT1).2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := U) measurableSet_closedBall hd hinj H
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F '' U) (f := H) fun z hz => by
      by_contra h3
      exact hz (hHs z h3), h2,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := f) fun v hv => by
        by_contra h3
        exact hv (hfU v h3)]
    refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
    have h3 := det_mirrorMatch hc hT1 (hleft v hv).2
    have h4 : inv (F v) = v := (hleft v hv).1
    change f v = |(fderiv ℝ (mirrorMatch a b c d) v).det| • (((J₀ (F v) : ℝ) : ℂ) * f (inv (F v)))
    simp only [J₀, h4]
    rw [h3.1, abs_neg, abs_of_pos (inv_pos.mpr h3.2), Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ h3.2.ne', Complex.ofReal_one, one_mul]
  -- the closed directions
  have hclosed : ∀ᶠ u in 𝓝 (0 : ℝ),
      χ (0, u) = mirrorClosed a b c d u ∧
      mirrorQ a d 1 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      mirrorQ a d 2 (mirrorClosed a b c d u) = Real.sqrt (1 - u ^ 2) ∧
      J (0, u) = (((d * Real.sqrt (1 - u ^ 2) - a * c * u / d) ^ 2 /
        (2 * b * (1 - u ^ 2)) : ℝ) : ℂ) ∧ u ^ 2 < 1 := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), mirrorClosed a b c d u ∈ U := by
      have h2 := (continuous_mirrorClosed a b c d).tendsto 0
      rw [mirrorClosed_zero] at h2
      exact h2.eventually (Metric.closedBall_mem_nhds _ hρ)
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), u ^ 2 < 1 := by
      have h4 : Continuous fun u : ℝ => u ^ 2 := by fun_prop
      exact h4.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [h1, h3, hc.closed_data] with u hu hu1 hd
    obtain ⟨r1, r2, q1, q2, sl, hm⟩ := hd
    have h5 : chartTriple (0, u) = ![0, 0, u] := by
      funext i
      fin_cases i <;> rfl
    have h6 : χ (0, u) = mirrorClosed a b c d u := by
      change inv (chartTriple (0, u)) = _
      rw [h5, ← hm]
      exact (hleft _ hu).1
    have h7 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨h6, q1, q2, ?_, hu1⟩
    change ((mirrorJac a b c d (χ (0, u)) : ℝ) : ℂ) = _
    rw [h6, mirrorJac, r1, r2, q1, q2, sl]
    generalize Real.sqrt (1 - u ^ 2) = w at h7 ⊢
    rw [← h7]
    push_cast
    ring
  -- the origin
  have h00 : χ 0 = ![a, 0, 0] := by
    have h1 := hclosed.self_of_nhds.1
    rw [mirrorClosed_zero] at h1
    exact h1
  have hDq : ∀ j : Fin 3, j ≠ 0 → HasFDerivAt (mirrorQ a d j) (0 : MirrorTriple →L[ℝ] ℝ)
      ![a, 0, 0] := by
    intro j hj
    have hd := hc.d_pos.ne'
    have h1 : (![a, 0, 0] : MirrorTriple) j = 0 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    have h2 : 1 - a ^ 2 - (0 : ℝ) ^ 2 = d ^ 2 := by linear_combination -hc.unit
    have p0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (![a, 0, 0] : MirrorTriple)
    have pj := hasFDerivAt_apply (𝕜 := ℝ) j (![a, 0, 0] : MirrorTriple)
    have h3 : 1 - (![a, 0, 0] : MirrorTriple) 0 ^ 2 - (![a, 0, 0] : MirrorTriple) j ^ 2 =
        d ^ 2 := by rw [h1, Matrix.cons_val_zero, h2]
    have h4 := (((p0.pow 2).const_sub 1).sub (pj.pow 2)).sqrt (by
      simp only [Pi.sub_apply, h3]
      positivity)
    have h5 := (p0.const_mul a).add (h4.const_mul d)
    refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    have h6 : Real.sqrt (1 - a ^ 2 - 0 ^ 2) = d := by rw [h2, Real.sqrt_sq hc.d_pos.le]
    simp only [Pi.sub_apply, h1, Matrix.cons_val_zero, h6, add_apply,
      smul_apply, sub_apply, neg_apply,
      ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hDQ : ∀ j : Fin 3, j ≠ 0 → HasFDerivAt (Q j) (0 : Plane × ℝ →L[ℝ] ℝ) 0 := by
    intro j hj
    have h1 := (hχ.differentiable (by simp) 0).hasFDerivAt
    have h2 := hDq j hj
    rw [← h00] at h2
    exact (h2.comp 0 h1).congr_fderiv (ContinuousLinearMap.zero_comp _)
  have hDΨ : fderiv ℝ Ψ 0 = 0 := by
    have h1 := ((hDQ 1 (by decide)).const_mul Y).add ((hDQ 2 (by decide)).const_mul X)
    rw [smul_zero, smul_zero, add_zero] at h1
    exact h1.fderiv
  have hDζ : fderiv ℝ ζ 0 = 0 := by
    have h1 := (hDQ 1 (by decide)).sub (hDQ 2 (by decide))
    rw [sub_zero] at h1
    exact h1.fderiv
  have hunit : ∀ v : Dir, v 0 ^ 2 + v 1 ^ 2 < T → ‖pullDir G (edgeDir e s ψ) v‖ = 1 := by
    intro v hv
    rw [pullDir, LinearIsometryEquiv.norm_map, edgeDir, LinearIsometryEquiv.norm_map]
    exact norm_rayOut_below hs hT1 ψ hv
  have hinner : ∀ v : Dir, v 0 ^ 2 + v 1 ^ 2 < T →
      ⟪pullDir G (edgeDir e s ψ) v, o 0⟫ = mirrorQ a d 1 v := by
    intro v hv
    have h1 : ⟪pullDir G (edgeDir e s ψ) v, o 0⟫ =
        ⟪rayOut s ψ v, e.linearIsometryEquiv (G.linearIsometryEquiv (o 0))⟫ := by
      rw [pullDir, edgeDir]
      rw [← G.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        ← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have h2 : s (v 0 ^ 2 + v 1 ^ 2) = mirrorRad 1 v := by
      rw [hs.2 _ (by rwa [abs_of_nonneg (by positivity)]), mirrorRad, radialCosine, sub_sub]
    rw [h1, inner_rayOut, h.firstImage.1, h.firstImage.2.1, h.firstImage.2.2, h2, mirrorQ]
    ring
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hclosed
  refine ⟨χ, J, Ψ, ζ, ε₁, ?_, fun u hu => ?_⟩
  swap
  · obtain ⟨h1, q1, q2, h2, -⟩ := hball (y := u) (by simpa using hu)
    refine ⟨h1, ?_, h2, ?_⟩
    · change Y * mirrorQ a d 1 (χ (0, u)) + X * mirrorQ a d 2 (χ (0, u)) = _
      rw [h1, q1, q2]
      ring
    · have hg : MirrorGood a b c d T (mirrorClosed a b c d u) := h1 ▸ hgood (chartTriple (0, u))
      rw [hinner _ hg.1, q1]
  have hnear : ∀ x : Plane × ℝ, ‖x‖ < ε₁ → ‖x.2‖ < ε₁ := fun x hx =>
    (norm_snd_le x).trans_lt hx
  have hcrit : ∀ u : ℝ, ((0 : Plane), u) ∈ tsupport (fun x => J x * q (χ x)) →
      (∀ᶠ w in 𝓝 u, Ψ (0, w) = (X + Y) * Real.sqrt (1 - w ^ 2) ∧ ζ (0, w) = 0) ∧ u ^ 2 < 1 := by
    intro u hu
    obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := hsupp hu
    have h1 : chartTriple (0, u) = F v := by
      rw [← hz]
      funext i
      fin_cases i <;> rfl
    have h2 : χ (0, u) = v := by
      change inv (chartTriple (0, u)) = v
      rw [h1]
      exact (hleft v hv).1
    -- the point lies on the closed directions
    have hvg := (hleft v hv).2
    have hm : mirrorMatch a b c d v = ![0, 0, u] := by
      change F v = _
      rw [← h1]
      funext i
      fin_cases i <;> rfl
    have hr := hvg.rad hT1
    have hcl := mirrorMatch_closed a b c d u v hc.d_pos.ne' hc.b_pos hc.split hc.unit hr.1.le
      hr.2.le hvg.2.2.1 hvg.2.2.2.1 hm
    have hu1 : u ^ 2 < 1 := by
      have h3 : 0 < Real.sqrt (1 - u ^ 2) := hcl.2.2.1 ▸ hvg.2.2.1
      have h4 := Real.sqrt_pos.mp h3
      linarith
    have hcont : ContinuousAt (fun w : ℝ => chartTriple (0, w)) u :=
      (contDiff_chartTriple.continuous.comp (by fun_prop)).continuousAt
    have hF : ∀ᶠ w in 𝓝 u, mirrorMatch a b c d (χ (0, w)) = ![0, 0, w] := by
      have h3 := hlocal v hv
      change ∀ᶠ z in 𝓝 (F v), F (inv z) = z at h3
      rw [← h1] at h3
      filter_upwards [hcont.eventually h3] with w hw
      refine hw.trans ?_
      funext i
      fin_cases i <;> rfl
    refine ⟨?_, hu1⟩
    filter_upwards [hF] with w hw
    have hwg := hgood (chartTriple (0, w))
    have hr' := hwg.rad hT1
    have hcl' := mirrorMatch_closed a b c d w (χ (0, w)) hc.d_pos.ne' hc.b_pos hc.split hc.unit
      hr'.1.le hr'.2.le hwg.2.2.1 hwg.2.2.2.1 hw
    constructor
    · change Y * mirrorQ a d 1 (χ (0, w)) + X * mirrorQ a d 2 (χ (0, w)) = _
      rw [hcl'.2.2.1, hcl'.2.2.2.1]
      ring
    · change mirrorQ a d 1 (χ (0, w)) - mirrorQ a d 2 (χ (0, w)) = 0
      rw [hcl'.2.2.1, hcl'.2.2.2.1, sub_self]
  refine
    { dir := contDiff_pullDir G (contDiff_two e hs.1 ψ φ).1
      shift := contDiff_pullShift G (contDiff_two e hs.1 ψ φ).1 (contDiff_two e hs.1 ψ φ).2
      density := hq
      compact := hqc
      unit := fun v hv => hunit v (hleft v (hqs (subset_tsupport q hv))).2.1
      chart := hχ
      jacobian := hJ
      chart_compact := hcomp
      change := hchange
      length := (contDiff_const.mul hQ1).add (contDiff_const.mul hQ2)
      slope := hQ1.sub hQ2
      phase := fun x hx y t => ?_
      radius := hε₁
      unit_near := fun x _ => hunit _ (hgood (chartTriple x)).1
      length_zero := fun w => by rw [hDΨ]; rfl
      slope_zero := fun w => by rw [hDζ]; rfl
      slope_closed := fun u hu => ?_
      length_crit := fun u hu0 hu => ?_
      slope_crit := fun u hu => ?_ }
  · have hv : χ x ∈ U := hqs (subset_tsupport q hx)
    have hm : mirrorMatch a b c d (χ x) = chartTriple x := hright _ hv
    have hg := hgood (chartTriple x)
    rw [h.phase hs y t hg.1 hg.2.1, hm, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change y 0 * x.1 0 + y 1 * x.1 1 + t * ζ x + Ψ x = x.1 0 * y 0 + x.1 1 * y 1 + t * ζ x + Ψ x
    ring
  · obtain ⟨h1, q1, q2, -, -⟩ := hball (y := u) (by simpa using hu)
    change mirrorQ a d 1 (χ (0, u)) - mirrorQ a d 2 (χ (0, u)) = 0
    rw [h1, q1, q2, sub_self]
  · obtain ⟨hn, hu1⟩ := hcrit u hu
    have h1 := fderiv_closed_direction ((contDiff_const.mul hQ1).add (contDiff_const.mul hQ2) :
      ContDiff ℝ ∞ Ψ) u
    have h0 : 0 < 1 - u ^ 2 := by linarith
    have h2 : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * u)) u := by
      simpa using ((hasDerivAt_id u).pow 2).const_sub 1
    have h3 := (h2.sqrt h0.ne').const_mul (X + Y)
    have h4 := h1.unique (h3.congr_of_eventuallyEq (hn.mono fun w hw => hw.1))
    rw [h4]
    have h5 := (Real.sqrt_pos.mpr h0).ne'
    exact mul_ne_zero hXY (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hu0))
      (mul_ne_zero two_ne_zero h5))
  · obtain ⟨hn, -⟩ := hcrit u hu
    have h1 := fderiv_closed_direction (hQ1.sub hQ2 : ContDiff ℝ ∞ ζ) u
    exact h1.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (hn.mono fun w hw => hw.2))

end HearingTetrahedra.Wave.RowEvaluation
