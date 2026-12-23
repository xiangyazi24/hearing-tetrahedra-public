import HearingTetrahedra.Wave.RowEvaluation.EndReadingStatements

/-!
# The hypotheses of the evaluation of an optical two-mirror row

Four statements: the straight cover of the carrier by one family with a two-mirror row at each
end and straight windows just before the active edges, the existence of tight end sections on
these windows, the remainder of the band beside them, and the reading of an end section. Each
end section of transverse mass `b` gives `-b / (4π)` times the glide profile and half of the
circle of the row at its end.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Rigidity HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The family of members run forwards, `d = 0`, or backwards, `d = 1`. -/
def directedFamily (x : ℝ → Path) (d : Fin 2) (s : ℝ) : Path :=
  if d = 0 then x s else reversePath (x s)

/-- The parameter of the end `0`, `b = false`, or of the end `width`, `b = true`. -/
def endParam (width : ℝ) (b : Bool) : ℝ := if b then width else 0

/-- **The straight windows before an active edge.** The member of the direction `d` at the end `b`
is on an edge at the time `tA` and straight during the time `ξ₀` before it. For every `ξ` up to
`ξ₀` there is a time window which starts `ξ` before the edge, in which the members near the end
are translates of the end member along the normal `n`, which points into the band, and lie in the
interior. -/
structure IncomingWindow (v : Fin 4 → Point) (x : ℝ → Path) (width : ℝ) (b : Bool) (d : Fin 2)
    (n : Point) (tA ξ₀ : ℝ) : Prop where
  /-- The length is positive. -/
  pos : 0 < ξ₀
  /-- The normal is a unit vector. -/
  unit : ‖n‖ = 1
  /-- At the time `tA` the end member is on an edge. -/
  edge : ∃ i j : Fin 4, i ≠ j ∧ bary v i (directedFamily x d (endParam width b) tA) = 0 ∧
    bary v j (directedFamily x d (endParam width b) tA) = 0
  /-- The end member arrives at the edge along a segment orthogonal to the normal. -/
  line : ∃ e : Point, ‖e‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ ∀ t ∈ Icc (tA - ξ₀) tA,
    directedFamily x d (endParam width b) t =
      directedFamily x d (endParam width b) tA + (t - tA) • e
  /-- The windows in which the band is straight. -/
  window : ∀ ξ ∈ Ioc 0 ξ₀, ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
    ∀ s ∈ Icc 0 width, |s - endParam width b| ≤ δ → ∀ t ∈ Icc (tA - ξ) (tA - ξ + τ),
      directedFamily x d s t =
          directedFamily x d (endParam width b) t + |s - endParam width b| • n ∧
        directedFamily x d s t ∈ tetrahedronInterior v

/-- **The band of an optical carrier with its end rows.** The carrier is the union of the shifts
of the members of a straight band and of their reverses, the two directed families are disjoint,
every member has the primitive period `L`, and the carrier traces exactly two rows, both optical
two-mirror rows, one at each end of the band. -/
structure OpticalBandData {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ}
    (rows : Fin n → PhysicalRow v hv L hL) (K : Set Path) (carried : Finset (Fin n))
    (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n) : Prop where
  /-- The members are straight and parallel. -/
  band : StraightBand v x width
  /-- The family is continuous. -/
  continuous : ContinuousOn x (Icc 0 width)
  /-- The carrier is the union of the two directed families. -/
  union : K = ⋃ s ∈ Icc 0 width,
    range (timeShift (x s)) ∪ range (timeShift (reversePath (x s)))
  /-- Different members have different orbits. -/
  injective : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, x t ∈ range (timeShift (x s)) → s = t
  /-- No reversed member is a shift of a member. -/
  disjoint : ∀ s ∈ Icc 0 width, ∀ t ∈ Icc 0 width, reversePath (x t) ∉ range (timeShift (x s))
  /-- The period is primitive. -/
  primitive : ∀ s ∈ Icc 0 width, ∀ c, timeShift (x s) c = x s → ∃ k : ℤ, c = (k : ℝ) * L
  /-- The carried rows are the two end rows. -/
  carried_eq : carried = {endRow false, endRow true}
  /-- The two end rows differ. -/
  ne : endRow false ≠ endRow true
  /-- The end rows are optical two-mirror rows. -/
  optical : ∀ b, OpticalTwoMirror (rows (endRow b)).row
  /-- The member at each end traces the contact set of its row. -/
  carries : ∀ b : Bool, Carries v L (range (timeShift (x (if b then width else 0))))
    (rows (endRow b)).contact
  /-- At each end and in both directions there are straight windows before the active edge. -/
  incoming : ∀ (b : Bool) (d : Fin 2), ∃ (n : Point) (tA ξ₀ : ℝ),
    IncomingWindow v x width b d n tA ξ₀
  /-- The members between the ends carry no row. -/
  interior : ∀ s ∈ Ioo 0 width, ∀ k, ¬ Carries v L (range (timeShift (x s))) (rows k).contact
  /-- Around every interior point the time and the parameter are Cartesian coordinates. -/
  full : ∀ s₀ ∈ Icc 0 width, ∀ t₀ : ℝ, x s₀ t₀ ∈ tetrahedronInterior v →
    ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
      ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
        x s t = x s₀ t₀ + (t - t₀) • d + (s - s₀) • n
  /-- The members are in the component of the first one. -/
  component : ∀ s ∈ Icc 0 width, x s ∈ connectedComponentIn (rays v L) (x 0)
  /-- The rows carried in this component are optical two-mirror rows. -/
  optical_component : ∀ y ∈ connectedComponentIn (rays v L) (x 0), ∀ k,
    Carries v L (range (timeShift y)) (rows k).contact → OpticalTwoMirror (rows k).row

/-- **The straight cover of an optical carrier.** One family, parametrized by the transverse
arclength, is straight, carries the two rows at its ends, and with its reverse fills the
carrier. -/
def OpticalStraightCover : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ carried : Finset (Fin n),
          (∀ i, i ∈ carried ↔ Carries v L K (rows i).contact) →
          (∃ i ∈ carried, OpticalTwoMirror (rows i).row) →
            ∃ (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
              OpticalBandData rows K carried x width endRow

/-- The end member of the direction `α.1` at the end `α.2`, started at the time `t`. -/
def endRay (x : ℝ → Path) (width : ℝ) (α : Fin 2 × Bool) (t : ℝ) : Path :=
  timeShift (directedFamily x α.1 (endParam width α.2)) t

/-- **A tight end section at the start of the ray `y`.** A flat section with an even profile
supported below `size`, with origin at `y 0`, transverse vector `n` and a longitudinal step which
goes from zero to one within less than `size` of the origin, on a straight piece of `y`; and it is
tight about `y` with the radii `r₀` and `r₁`. -/
structure EndSectionAt {v : Fin 4 → Point} {L : ℝ} (y : Path) (n : Point) (r₀ r₁ size : ℝ)
    (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ) : Prop where
  /-- The section is flat. -/
  flat : FlatSection v L η₀ X P
  /-- The transverse profile is an end profile. -/
  profile : EndProfile P inner outer
  /-- The transverse support is small. -/
  small : outer < size
  /-- The origin is the starting point of the ray. -/
  origin : P.origin = y 0
  /-- The transverse vector. -/
  across : P.frame 1 = n
  /-- The step goes from zero to one close to the origin, where the ray is straight. -/
  step : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ s ≤ -ℓ, P.step s = 0) ∧ (∀ s, ℓ ≤ s → P.step s = 1) ∧
    ∀ s ∈ Icc (-ℓ) (2 * ℓ), y s = P.origin + s • P.frame 0
  /-- The section is tight about the ray. -/
  tight : TightSection X P y η₀ r₀ r₁

/-- **The existence of tight end sections** on the straight windows of an optical band, for every
small outer radius and all inner radii and sizes. -/
def OpticalTightSections : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          OpticalBandData rows K carried x width endRow → ∀ (α : Fin 2 × Bool) (nv : Point)
            (tA ξ₀ : ℝ), IncomingWindow v x width α.2 α.1 nv tA ξ₀ → ∀ ξ ∈ Ioc 0 ξ₀,
              ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∀ r₁ size : ℝ, 0 < r₁ → 0 < size →
                ∃ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ ∧
                  EndSectionAt (endRay x width α (tA - ξ)) nv r₀ r₁ size X P inner outer η₀

/-- **The remainder of an optical band.** For tight end sections with small radii, one for each
direction and each end, the rest of the band is a remainder. -/
def OpticalBandRemainder : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          OpticalBandData rows K carried x width endRow →
            ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ (nv : Fin 2 × Bool → Point) (tA ξ₀ ξ : Fin 2 × Bool → ℝ),
              (∀ α, IncomingWindow v x width α.2 α.1 (nv α) (tA α) (ξ₀ α)) →
              (∀ α, 0 < ξ α ∧ ξ α ≤ ξ₀ α ∧ ξ α ≤ ξ₁) →
              ∃ R : ℝ, 0 < R ∧ ∀ r₀ ∈ Ioc 0 R, ∃ r₁ size : ℝ, 0 < r₁ ∧ 0 < size ∧
                ∀ (X : Fin 2 × Bool → RaySection v L) (P : Fin 2 × Bool → SectionProfile)
                  (inner outer η₀ : Fin 2 × Bool → ℝ), (∀ α, 0 < η₀ α) →
                  (∀ α, EndSectionAt (endRay x width α (tA α - ξ α)) (nv α) r₀ r₁ size
                    (X α) (P α) (inner α) (outer α) (η₀ α)) →
                  ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
                    BandRemainder v L B K η ε X Prod.fst (fun α => endMass (P α)) width

/-- **The reading of an end section at an optical row.** At a suitable small distance before the
active edge, a tight section with small radii gives, summed over the marks, minus its transverse
mass over `4π` times the glide profile, a multiple of the pure oscillation, and half of the circle
of the row. -/
def OpticalEndReading : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v))
      (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ (carried : Finset (Fin n))
          (x : ℝ → Path) (width : ℝ) (endRow : Bool → Fin n),
          OpticalBandData rows K carried x width endRow → ∀ (α : Fin 2 × Bool) (nv : Point)
            (tA ξ₀ : ℝ), IncomingWindow v x width α.2 α.1 nv tA ξ₀ → ∀ ξ₁ : ℝ, 0 < ξ₁ →
              ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ ξ₀ ∧ ξ ≤ ξ₁ ∧ ∀ r₀ : ℝ, 0 < r₀ →
                ∃ r₁ size : ℝ, 0 < r₁ ∧ 0 < size ∧
                  ∀ (X : RaySection v L) (P : SectionProfile) (inner outer η₀ : ℝ), 0 < η₀ →
                    EndSectionAt (endRay x width α (tA - ξ)) nv r₀ r₁ size X P inner outer η₀ →
                    ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧
                      ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
                        ∀ (m : ℕ) (θ : (Fin (m + 2) → ℝ) → ℝ), Sampling θ ρ η →
                          ∀ w : Fin (m + 2) → MarkedPoint (m + 1) → ℝ,
                            (∀ j, X.Realizes ε (rotatedLaw θ j) (w j)) →
                            ∃ q : Polynomial ℂ, RapidDecay fun k =>
                              (∑ j, dirichletTrace B (w j) k) +
                                ((endMass P / (4 * Real.pi) : ℝ) : ℂ) * glideProfile L k -
                                q.eval (k : ℂ) *
                                  Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) -
                                (1 / 2 : ℂ) * rowCircle χ L (rows (endRow α.2)).row k

end HearingTetrahedra.Wave.RowEvaluation
