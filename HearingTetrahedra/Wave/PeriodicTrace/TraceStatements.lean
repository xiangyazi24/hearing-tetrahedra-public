import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.Wave.PeriodicTrace.Carriers
import HearingTetrahedra.Wave.PeriodicTrace.EigenModes
import HearingTetrahedra.Wave.PeriodicTrace.RowCircle
import Mathlib.Order.CompletePartialOrder

/-!
# The analytic and geometric statements behind the first-active trace

Each definition below is one statement about tetrahedra: the census of one wave type, the
geometry of the periodic rays, the rapid decay of a marked trace that no periodic ray visits,
and the evaluation of the trace localized near one carrier. No statement mentions an asymptotic
expansion, a coefficient sequence or a Borel transform.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Dirichlet
open HearingTetrahedra.Rigidity HearingTetrahedra.FirstActive HearingTetrahedra.FourFacePaths
open HearingTetrahedra.ContactTypes (SupportLabel)

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- Decay faster than every power at infinity. -/
def RapidDecay (f : ℝ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ᶠ k : ℝ in atTop, ‖f k‖ ≤ C / k ^ N

/-- The tetrahedra of the wave comparison: one of the five wave types, with the
comparison domain in the nonzero partition case. -/
def WaveShape (v : Fin 4 → Point) : Prop :=
  ∃ l : SupportLabel, WaveCensusType l ∧ l.Holds v ∧
    (l = .pair false → NonzeroPairComparisonDomain v)

/-- The marked trace of the Dirichlet half-wave group with a real joint weight. -/
def dirichletTrace {v : Fin 4 → Point} (B : DirichletEigenbasis (tetrahedronInterior v)) {m : ℕ}
    (w : MarkedPoint m → ℝ) (k : ℝ) : ℂ :=
  cyclicTrace (eigenModes B) (eigenFrequency B) (fun z => ((w z : ℝ) : ℂ)) k

/-- A carrier traces a contact set: a member of the carrier visits the corners of
a feasible triangle with this hull, in order, within one period. -/
def Carries (v : Fin 4 → Point) (L : ℝ) (K : Set Path) (S : Set Point) : Prop :=
  ∃ q : Triple, contactSet q = S ∧ FeasibleTriangle v q ∧ trianglePerimeter q = L ∧
    ∃ y ∈ K, ∃ t₀ t₁ t₂ : ℝ, t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₀ + L ∧
      y t₀ = q.1 ∧ y t₁ = q.2.1 ∧ y t₂ = q.2.2

/-- The census of one type: the first active time is finite and positive, and its
least contact sets are listed exactly once by finitely many physical rows. -/
def CensusOf (l : SupportLabel) : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), l.Holds v →
    (l = .pair false → NonzeroPairComparisonDomain v) →
    ∃ (L : ℝ) (hL : 0 < L), firstActive v = (L : WithTop ℝ) ∧
      ∃ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL),
        0 < n ∧ CompleteFirstActiveCensus v hv L hL rows

/-- Up to the first active time, the periods of periodic rays are isolated. -/
def PeriodIsolation : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → WaveShape v →
    ∀ L : ℝ, 0 < L → (L : WithTop ℝ) ≤ firstActive v →
      ∃ ε : ℝ, 0 < ε ∧ ∀ T ∈ Ioo (L - ε) (L + ε), (rays v T).Nonempty → T = L

/-- Up to the first active time, the periodic rays of one period form finitely
many disjoint compact carriers. -/
def FiniteCarriers : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → WaveShape v →
    ∀ L : ℝ, 0 < L → (L : WithTop ℝ) ≤ firstActive v →
      (carriers v L).Finite ∧ (carriers v L).PairwiseDisjoint id ∧
        ∀ K ∈ carriers v L, IsCompact K

/-- At the first active time every least contact set is traced by exactly one
carrier. -/
def MinimizersCarried : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → WaveShape v →
    ∀ L : ℝ, 0 < L → firstActive v = (L : WithTop ℝ) →
      ∀ S : Set Point, MinimizingContactSet v L S → ∃! K, K ∈ carriers v L ∧ Carries v L K S

/-- A marked trace decays rapidly if its weight allows only positive delays and
no tuple in its support is visited by a ray whose period is the total delay. -/
def ForbiddenTrace : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (m : ℕ) (w : MarkedPoint m → ℝ),
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ z ∈ tsupport w, ∀ j, 0 < z.2 j) →
      (∀ z ∈ tsupport w, ∀ y : Path, PeriodicRay v (∑ j, z.2 j) y → ¬ Visits y z) →
      RapidDecay (dirichletTrace B w)

/-- The trace localized near one carrier is a multiple of the glide profile, a
polynomial multiple of the pure oscillation, and one circle integral for each
row in the given set, up to a rapidly decaying error. The multiple of the glide
profile does not depend on the localization. -/
def CarrierEvaluation {v : Fin 4 → Point} (B : DirichletEigenbasis (tetrahedronInterior v))
    (L : ℝ) (K : Set Path) {n : ℕ} (rows : Fin n → Row) (carried : Finset (Fin n)) : Prop :=
  ∃ (a : ℂ) (δ ε η : ℝ), 0 < δ ∧ 0 < ε ∧ 0 < η ∧
    ∀ χ : ℝ → ℝ, CircleCutoff χ δ → ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
      ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η →
        ∀ A : MarkedPoint m → ℝ, Selects v L K θ A →
          ∃ p : Polynomial ℂ, RapidDecay fun k =>
            dirichletTrace B (fun z => A z * θ z.2) k - a * glideProfile L k -
              p.eval (k : ℂ) * Complex.exp (Complex.I * ((k * L : ℝ) : ℂ)) -
              ∑ i ∈ carried, rowCircle χ L (rows i) k

/-- Up to the first active time, a carrier that traces no least contact set has
no circle integral. -/
def ImageEvaluation : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v → WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (L : ℝ), 0 < L →
      (L : WithTop ℝ) ≤ firstActive v → ∀ K ∈ carriers v L,
        (∀ S, MinimizingContactSet v L S → ¬ Carries v L K S) →
        CarrierEvaluation B L K (fun i : Fin 0 => i.elim0) ∅

/-- The ownership slot agrees with the feet: a row with open opposite feet and a
nondegenerate reflection angle is a two-mirror row, counted with both directions. -/
def ProperOwner {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (p : PhysicalRow v hv L hL) : Prop :=
  Nonempty (Inverse.OpenOppositeFeet (periodVertices v L hL) p.ρ) → p.row.key.Q < 1 →
    p.row.owner = .c3

/-- Evaluation of the carriers at the first active time that trace a row of one
kind. The conclusion lists all rows traced by the carrier. -/
def EvaluationOf (kind : Row → Prop) : Prop :=
  ∀ (v : Fin 4 → Point) (hv : AffineIndependent ℝ v), WaveShape v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (L : ℝ) (hL : 0 < L),
      firstActive v = (L : WithTop ℝ) →
      ∀ (n : ℕ) (rows : Fin n → PhysicalRow v hv L hL), CompleteFirstActiveCensus v hv L hL rows →
        (∀ i, ProperOwner (rows i)) → ∀ K ∈ carriers v L, ∀ carried : Finset (Fin n),
          (∀ i, i ∈ carried ↔ Carries v L K (rows i).contact) →
          (∃ i ∈ carried, kind (rows i).row) →
          CarrierEvaluation B L K (fun i => (rows i).row) carried

/-- Two-mirror rows whose frozen angle is not a pole. The two running wedge terms may
still have a pole at the centre; it cancels in their average. -/
def RegularTwoMirror (r : Row) : Prop := r.owner = .c3 ∧ r.fixed.isRegular

/-- Two-mirror rows whose frozen angle is a pole, at the end of a glide band. -/
def OpticalTwoMirror (r : Row) : Prop := r.owner = .c3 ∧ r.fixed.isPole

/-- Retraced perpendiculars from an active edge whose frozen angle is not a pole. -/
def RetracedPerpendicular (r : Row) : Prop := r.key.Q = 1 ∧ r.fixed.isRegular

/-- Planar rows: zero frozen angle, including a cap before the altitude clock. -/
def PlanarRow (r : Row) : Prop := r.key.Q < 1 ∧ r.owner ≠ .c3 ∧ r.fixed.isZeroAngle

/-- Rows of the altitude carrier: a tied perpendicular, or the vertex row. -/
def AltitudeRow (r : Row) : Prop :=
  (r.key.Q = 1 ∧ r.fixed.isPole) ∨ (r.key.Q < 1 ∧ r.owner ≠ .c3 ∧ ¬ r.fixed.isZeroAngle)

/-- Every row is of one of the five kinds. -/
theorem row_kind (r : Row) : RegularTwoMirror r ∨ OpticalTwoMirror r ∨
    RetracedPerpendicular r ∨ PlanarRow r ∨ AltitudeRow r := by
  obtain ⟨o, k, f, hs⟩ := r
  have hf : f.isRegular ∨ f.isPole := by
    cases f <;> simp [Frozen.isRegular, Frozen.isPole]
  by_cases ho : o = .c3
  · exact hf.elim (fun h => Or.inl ⟨ho, h⟩) fun h => Or.inr (Or.inl ⟨ho, h⟩)
  have hQ : k.Q = 1 ∨ k.Q < 1 := by
    cases o with
    | c3 => exact absurd rfl ho
    | ordinaryPlanar | capPlanar | apex => exact Or.inr hs.1
    | ordinaryHA | tieI | tieK => exact Or.inl hs.1
  rcases hQ with hQ | hQ
  · exact hf.elim (fun h => Or.inr (Or.inr (Or.inl ⟨hQ, h⟩)))
      fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hQ, h⟩))))
  · by_cases hz : f.isZeroAngle
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hQ, ho, hz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hQ, ho, hz⟩))))

/-- The row with the slot that agrees with the feet. The contact triangle,
the key and the frozen number do not change. -/
theorem exists_proper_row {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    (p : PhysicalRow v hv L hL) :
    ∃ q : PhysicalRow v hv L hL, q.contact = p.contact ∧ ProperOwner q := by
  classical
  by_cases h : Nonempty (Inverse.OpenOppositeFeet (periodVertices v L hL) p.ρ) ∧ p.row.key.Q < 1
  · obtain ⟨⟨f⟩, hQ⟩ := h
    exact ⟨{ p with
      row := ⟨.c3, p.row.key, p.row.fixed, hQ⟩
      key_computed := p.key_computed
      key_law := p.key_law
      frozen_le_half := p.frozen_le_half
      frozen_chart := p.frozen_chart
      frozen_computed := p.frozen_computed
      feet := ⟨fun _ => f⟩ }, rfl, fun _ _ => rfl⟩
  · exact ⟨p, rfl, fun hf hQ => absurd ⟨hf, hQ⟩ h⟩

/-- A complete census can be listed by rows whose slots agree with the feet. -/
theorem exists_proper_census {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}
    {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}
    (h : CompleteFirstActiveCensus v hv L hL rows) :
    ∃ rows' : Fin n → PhysicalRow v hv L hL, CompleteFirstActiveCensus v hv L hL rows' ∧
      ∀ i, ProperOwner (rows' i) := by
  choose q hq hp using fun i => exists_proper_row (rows i)
  refine ⟨q, ?_, hp⟩
  unfold CompleteFirstActiveCensus at h ⊢
  simpa only [hq] using h

/-- Before the first active time there is no least contact set. -/
theorem no_minimizer_before {v : Fin 4 → Point} {L : ℝ} (h : (L : WithTop ℝ) < firstActive v)
    (S : Set Point) : ¬ MinimizingContactSet v L S := by
  rintro ⟨q, _, hq, hL, _⟩
  apply not_le.mpr h
  unfold firstActive
  rw [if_pos ⟨q, hq⟩]
  apply WithTop.coe_le_coe.mpr
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    unfold trianglePerimeter
    positivity
  · exact ⟨q, hq, hL⟩

end HearingTetrahedra.Wave.PeriodicTrace
