import HearingTetrahedra.ContactTypes.PairDiameters

/-!
# The three neighbor pairs at a maximizing singleton diameter

A zero-weight contact is compared by its squared midpoint excess. This computation works equally
in either orientation.

Pairs of neighbours of a face diameter and the two singleton types.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Squared excess of a neighboring face vector at the singleton midpoint. -/
def excess (a b : Point) : ℝ := ‖b‖^2+⟪a,b⟫

/-- Both ways of inserting the neighbor give exactly the same ordered radius test. -/
theorem neighbor_excess (a b : Point) :
    let M := (1/2:ℝ) • a
    let R := ‖a‖/2
    (‖a+b-M‖≤R ↔ excess a b ≤ 0) ∧ (‖-b-M‖≤R ↔ excess a b ≤ 0) ∧
    (‖a+b-M‖=R ↔ excess a b = 0) ∧ (‖-b-M‖=R ↔ excess a b = 0) := by
  let M := (1/2:ℝ) • a
  have e : a+b-M=M+b := by dsimp [M]; module
  have f : -b-M= -(M+b) := by abel
  have sq : ‖M+b‖^2=(‖a‖/2)^2+excess a b := by
    rw [norm_add_sq_real,half_norm a,excess]
    change (‖a‖/2)^2 + 2*⟪(1/2:ℝ) • a,b⟫ + ‖b‖^2 = _
    rw [real_inner_smul_left]; ring
  have n₁ := norm_nonneg (M+b); have n₂ := norm_nonneg a
  change (‖a+b-M‖≤_ ↔ _) ∧ (‖-b-M‖≤_ ↔ _) ∧ (‖a+b-M‖=_ ↔ _) ∧ (‖-b-M‖=_ ↔ _)
  rw [e,f,norm_neg]
  have L := sq_le_sq₀ n₁ (show 0≤‖a‖/2 by positivity)
  have U := sq_le_sq₀ (show 0≤‖a‖/2 by positivity) n₁
  have leI : ‖M+b‖≤‖a‖/2 ↔ excess a b ≤ 0 := by rw [←L,sq]; constructor <;> intro H <;> linarith
  have eqI : ‖M+b‖=‖a‖/2 ↔ excess a b = 0 := by
    constructor
    · intro H; rw [H] at sq; linarith
    · intro H; apply le_antisymm (leI.mpr H.le); apply U.mp; rw [sq,H,add_zero]
  exact ⟨leI,leI,eqI,eqI⟩

/-- Two antipodes in a containing ball of radius at most their half-distance
force the midpoint; works without a nonzero-diameter assumption. -/
theorem antipodes_pin {a C : Point} {r : ℝ} (h0 : ‖(0:Point)-C‖≤r) (h1 : ‖a-C‖≤r)
    (hr : r≤‖a‖/2) : r=‖a‖/2 ∧ C=(1/2:ℝ) • a := by
  have hr0 : 0≤r := (norm_nonneg _).trans h0
  have he := norm_sub_le (a-C) (0-C)
  rw [sub_sub_sub_cancel_right,sub_zero] at he
  have eqr : r=‖a‖/2 := by linarith
  have hh₀ := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hh₁ := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [zero_sub,norm_neg,eqr] at hh₀
  rw [norm_sub_sq_real,eqr] at hh₁
  refine ⟨eqr,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have sq := norm_sub_sq_real C ((1/2:ℝ) • a)
  rw [real_inner_smul_right,half_norm] at sq
  nlinarith [norm_nonneg (C-(1/2:ℝ) • a), real_inner_comm C a]

/-- A singleton row with its two neighbor insertions, in the stated order. -/
def adjacentRow (a b c : Point) : Face → Point := ![0,a,a+b,-c]

/-- Any upper bound by the singleton half-length forces both neighbor guards. -/
theorem adjacent_guards {a b c : Point} (g : Row (adjacentRow a b c)) (h : g.radius≤‖a‖/2) :
    excess a b≤0 ∧ excess a c≤0 := by
  obtain ⟨hr,hM⟩ := antipodes_pin (g.encloses 0) (g.encloses 1) h
  have hx := g.encloses 2; have hy := g.encloses 3
  rw [hr,hM] at hx hy
  exact ⟨(neighbor_excess a b).1.mp hx,(neighbor_excess a c).2.1.mp hy⟩

/-- Two closed midpoint guards conversely determine the entire local row and
make four contacts equivalent to two zero excesses. -/
theorem adjacent_fields {a b c : Point} (g : Row (adjacentRow a b c))
    (hb : excess a b≤0) (hc : excess a c≤0) :
    g.radius=‖a‖/2 ∧ ((∀ i, ‖adjacentRow a b c i-mean (adjacentRow a b c) g.weight‖=g.radius) ↔
      excess a b=0 ∧ excess a c=0) := by
  let M := (1/2:ℝ) • a
  have e0 : ‖(0:Point)-M‖=‖a‖/2 := by simpa [M] using half_norm a
  have e1 : ‖a-M‖=‖a‖/2 := by rw [show a-M=M by dsimp [M]; module]; exact half_norm a
  have E : CumulativeOrders.Encloses (adjacentRow a b c) M (‖a‖/2) := by
    intro i
    fin_cases i
    · exact e0.le
    · exact e1.le
    · exact (neighbor_excess a b).1.mpr hb
    · exact (neighbor_excess a c).2.1.mpr hc
  obtain ⟨hr,hM⟩ := antipodes_pin (g.encloses 0) (g.encloses 1) (g.minimum.2 M _ E)
  refine ⟨hr,?_⟩
  rw [hr,hM]
  constructor
  · intro h
    exact ⟨(neighbor_excess a b).2.2.1.mp (h 2),(neighbor_excess a c).2.2.2.mp (h 3)⟩
  · rintro ⟨B,C⟩ i
    fin_cases i
    · exact e0
    · exact e1
    · exact (neighbor_excess a b).2.2.1.mpr B
    · exact (neighbor_excess a c).2.2.2.mpr C

/-- The two neighbors seen in the canonical three rows. -/
def incidentRows (u : Face → Point) : Fin 3 → Face → Point :=
  ![adjacentRow (u 0) (u 1) (u 2), adjacentRow (u 0) (u 1) (u 3),
    adjacentRow (u 0) (u 2) (u 3)]

/-- The neighbor-pair incidence list is an identity on vertices. -/
theorem cumulative_incident (u : Face → Point) (h : u 0+u 1+u 2+u 3=0) :
    CumulativeOrders.cumulativeOrdersOfSteps u=incidentRows u := by
  have eq3 := eq_neg_of_add_eq_zero_right h
  funext k j
  fin_cases k <;> fin_cases j <;>
    simp [CumulativeOrders.cumulativeOrdersOfSteps,CumulativeOrders.cumulativeOrders,incidentRows,adjacentRow,Matrix.cons_val,eq3]

/-- Read off which neighbor pairs are four-contact winners. -/
theorem incident_reading (u : Face → Point) (g : ∀ k, Row (incidentRows u k))
    (h₁ : excess (u 0) (u 1) ≤ 0) (h₂ : excess (u 0) (u 2) ≤ 0)
    (h₃ : excess (u 0) (u 3) ≤ 0) :
    FullAtMax (incidentRows u) g ↔
      (excess (u 0) (u 1)=0 ∧ excess (u 0) (u 2)=0) ∨
      (excess (u 0) (u 1)=0 ∧ excess (u 0) (u 3)=0) ∨
      (excess (u 0) (u 2)=0 ∧ excess (u 0) (u 3)=0) := by
  obtain ⟨r0,k0⟩ := adjacent_fields (g 0) h₁ h₂
  obtain ⟨r1,k1⟩ := adjacent_fields (g 1) h₁ h₃
  obtain ⟨r2,k2⟩ := adjacent_fields (g 2) h₂ h₃
  have rad (k : Fin 3) : (g k).radius=‖u 0‖/2 := by fin_cases k <;> assumption
  have mx (k j : Fin 3) : (g j).radius≤(g k).radius := (rad j).trans_le (rad k).symm.le
  constructor
  · rintro ⟨k,_,hp⟩
    fin_cases k
    · exact Or.inl (k0.mp hp)
    · exact Or.inr (Or.inl (k1.mp hp))
    · exact Or.inr (Or.inr (k2.mp hp))
  · rintro (h|h|h)
    · exact ⟨0,mx 0,k0.mpr h⟩
    · exact ⟨1,mx 1,k1.mpr h⟩
    · exact ⟨2,mx 2,k2.mpr h⟩

/-- Eliminate the equality of dependent arrays before transporting any rows. -/
theorem incident_transport (u : Face → Point) (P : Fin 3 → Face → Point)
    (hP : P=incidentRows u) (g : ∀ i, Row (P i)) :
    ((∀ k, (g k).radius≤‖u 0‖/2) →
      excess (u 0) (u 1)≤0 ∧ excess (u 0) (u 2)≤0 ∧ excess (u 0) (u 3)≤0) ∧
    (excess (u 0) (u 1)≤0 → excess (u 0) (u 2)≤0 → excess (u 0) (u 3)≤0 →
      (FullAtMax P g ↔
      (excess (u 0) (u 1)=0 ∧ excess (u 0) (u 2)=0) ∨
      (excess (u 0) (u 1)=0 ∧ excess (u 0) (u 3)=0) ∨
      (excess (u 0) (u 2)=0 ∧ excess (u 0) (u 3)=0))) := by
  subst P
  refine ⟨?_,incident_reading u g⟩
  intro H
  obtain ⟨h1,h2⟩ := adjacent_guards (g 0) (H 0)
  obtain ⟨_,h3⟩ := adjacent_guards (g 1) (H 1)
  exact ⟨h1,h2,h3⟩

/-- Balance is valid also after an arbitrary face reindexing. -/
theorem relabel_balance (v : Face → Point) (σ : Equiv.Perm Face) :
    steps v (σ 0)+steps v (σ 1)+steps v (σ 2)+steps v (σ 3)=0 := by
  have h := congrArg (toLp 2) (AreaNormals.outward_balance v σ)
  simpa only [steps,toLp_add,toLp_zero] using h

/-- Physical singleton maximizers with a full-contact witness give two
zero slacks and the remaining sign in the face labeling. -/
theorem singleton_of_maxlength {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : FourOn v) (k : Fin 3) (hk : k∈winners v) (σ : Equiv.Perm Face)
    (hr : (certificate v k).radius=‖steps v (σ 0)‖/2) :
    Single v true ∨ Single v false := by
  classical
  let u := steps v ∘ σ
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps u i))
  obtain ⟨H,B⟩ := chart_reading v hv σ g
  change FourOn v ↔ FullAtMax (CumulativeOrders.cumulativeOrdersOfSteps u) g at H
  have HH := H.mp h
  have hR (i) : (g i).radius ≤ ‖u 0‖/2 := (B k hk i).trans_eq hr
  have E := cumulative_incident u (relabel_balance v σ)
  obtain ⟨guards,readout⟩ := incident_transport u _ E g
  obtain ⟨h1,h2,h3⟩ := guards hR
  have hh := (readout h1 h2 h3).mp HH
  have make (τ : Equiv.Perm Face)
      (hn : ∀ j : Fin 3, excess (steps v (τ 0)) (steps v (τ j.succ))≤0)
      (hz1 : excess (steps v (τ 0)) (steps v (τ 1))=0)
      (hz2 : excess (steps v (τ 0)) (steps v (τ 2))=0) :
      Single v true ∨ Single v false := by
    by_cases z : excess (steps v (τ 0)) (steps v (τ 3))=0
    · exact Or.inl ⟨τ,hn,hz1,hz2,iff_of_true z rfl⟩
    · exact Or.inr ⟨τ,hn,hz1,hz2,iff_of_false z (by decide)⟩
  rcases hh with ⟨z1,z2⟩|⟨z1,z3⟩|⟨z2,z3⟩
  · apply make σ _ z1 z2
    intro j; fin_cases j <;> assumption
  · apply make ((Equiv.swap 2 3).trans σ)
    · intro j; fin_cases j <;>
        simp_all [Equiv.swap_apply_def,Function.comp_apply,u]
    · simpa [u,Equiv.swap_apply_def] using z1
    · simpa [u,Equiv.swap_apply_def] using z3
  · apply make ((Equiv.swap 1 3).trans σ)
    · intro j; fin_cases j <;>
        simp_all [Equiv.swap_apply_def,Function.comp_apply,u]
    · simpa [u,Equiv.swap_apply_def] using z3
    · simpa [u,Equiv.swap_apply_def] using z2

/-- Both singleton types have four contacts. -/
theorem Single.four_on {v : Face → Point} (hv : AffineIndependent ℝ v)
    {all : Bool} (h : Single v all) : FourOn v := by
  classical
  obtain ⟨σ,hn,h1,h2,_⟩ := h
  let u := steps v ∘ σ
  let g := fun i => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps u i))
  have H := (chart_reading v hv σ g).1
  change FourOn v ↔ FullAtMax (CumulativeOrders.cumulativeOrdersOfSteps u) g at H
  apply H.mpr
  have E := cumulative_incident u (relabel_balance v σ)
  exact ((incident_transport u _ E g).2 (hn 0) (hn 1) (hn 2)).mpr (Or.inl ⟨h1,h2⟩)

end HearingTetrahedra.ContactTypes
