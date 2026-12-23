import HearingTetrahedra.ContactTypes.ChartSignatures
import HearingTetrahedra.ContactTypes.PairDefectInvariance

/-!
# A tetrahedron with four contacts has exactly one type

The number of positive weights, the number of maximizing orders, and the number of maximizing orders
with four contacts distinguish the types, except for `pair true` and `pair false`. These two are
distinguished by the vanishing of the Crelle numerator.
-/
noncomputable section
namespace HearingTetrahedra.ContactTypes
open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace
open Classical

/-- The nine types of tetrahedra with four contacts.

The *contacts* are the partial sums of a maximizing cyclic order of the outward area vectors that
lie on the least enclosing sphere. The *support* is the set of contacts with positive weight in the
barycentric representation of the centre.

| Label | Short name | Support |
|---|---|---|
| `interior 0`, `interior 1`, `interior 2` | Int₁, Int₂, Int₃ | all four contacts, for one, two or three maximizing orders |
| `triangle false` | Tri₁ | an acute triangle, and one of the two insertions touches the sphere |
| `triangle true` | Tri₂ | an acute triangle, and both insertions touch the sphere |
| `pair true` | Pair₀ | the diameter `aᵢ + aⱼ`, with Crelle numerator zero |
| `pair false` | Pair∗ | the diameter `aᵢ + aⱼ`, with nonzero Crelle numerator |
| `single true` | Single₃ | the diameter `aᵢ`, and all three neighbours touch the sphere |
| `single false` | Single₂ | the diameter `aᵢ`, and exactly two neighbours touch the sphere | -/
inductive SupportLabel where
  | interior (k : Fin 3)
  | triangle (both : Bool)
  | pair (zero : Bool)
  | single (all : Bool)
  deriving DecidableEq

/-- The tetrahedron `v` is of the given type. -/
def SupportLabel.Holds (v : Face → Point) : SupportLabel → Prop
  | .interior k => Interior v (k.val+1)
  | .triangle b => Triangle v b
  | .pair b => Pair v b
  | .single b => Single v b

/-- The number of positive weights in a maximizing order of a tetrahedron of the given type. -/
def SupportLabel.t : SupportLabel → ℕ
  | .interior _ => 4 | .triangle _ => 3 | .pair _ => 2 | .single _ => 2

/-- The number of maximizing orders of a tetrahedron of the given type. -/
def SupportLabel.m : SupportLabel → ℕ
  | .interior i => i.val+1 | .triangle _ => 2 | .pair _ => 2 | .single _ => 3

/-- The number of maximizing orders with four contacts for a tetrahedron of the given type. -/
def SupportLabel.c : SupportLabel → ℕ
  | .interior i => i.val+1 | .triangle b => if b then 2 else 1
  | .pair _ => 2 | .single b => if b then 3 else 1

/-- The three orders of a tetrahedron of a given type have the numbers `t`, `m` and `c` of that
type. -/
theorem SupportLabel.signature (v : Face → Point) (hv : AffineIndependent ℝ v)
    (l : SupportLabel) (h : l.Holds v) : Sig (points v) (certificate v) l.t l.m l.c := by
  classical
  cases l with
  | interior k => exact strict_signature h
  | triangle b =>
    obtain ⟨σ,O,R,B,hY,hC,ht,hb⟩ := h
    let g := fun k => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    exact sig_to_physical v hv σ g (triangle_chart_sig CumulativeOrders.PlanarComparison.triangle_comparison
      (chart_indep_rows v hv σ) B hY hC ht hb g)
  | pair b =>
    obtain ⟨σ,hx,hy,_⟩ := h
    let g := fun k => Classical.choice (row_exists (CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ σ) k))
    exact sig_to_physical v hv σ g (pair_chart_sig CumulativeOrders.PlanarComparison.diameter_comparison
      (chart_indep_rows v hv σ) hx hy g)
  | single b =>
    obtain ⟨σ,hn,h1,h2,hAll⟩ := h
    let u := steps v ∘ σ
    let P := CumulativeOrders.cumulativeOrdersOfSteps u
    let g := fun k => Classical.choice (row_exists (P k))
    exact sig_to_physical v hv σ g (singleton_chart_sig_transport u P
      (cumulative_incident u (relabel_balance v σ)) g (chart_indep_rows v hv σ) h1 h2 (hn 2) hAll)

/-- The type that belongs to three numbers `t`, `m` and `c` and, for a pair, to the vanishing of the
Crelle numerator. -/
private def decode (v : Face → Point) (t m c : ℕ) : SupportLabel :=
  if t=4 then .interior ⟨(m-1)%3, Nat.mod_lt _ (by decide)⟩
  else if t=3 then .triangle (decide (c=2))
  else if m=2 then .pair (decide (pairDiscriminant (steps v)=0))
  else .single (decide (c=3))

/-- The type of a tetrahedron is recovered from its numbers `t`, `m` and `c` and its Crelle
numerator. -/
private theorem decode_held {v : Face → Point} {l : SupportLabel} (h : l.Holds v) :
    decode v l.t l.m l.c = l := by
  cases l with
  | interior k =>
    simp [decode,SupportLabel.t,SupportLabel.m,Nat.mod_eq_of_lt k.isLt]
  | triangle b =>
    cases b <;> simp [decode,SupportLabel.t,SupportLabel.c]
  | pair b =>
    have H := (show Pair v b from h).discriminant
    cases b
    · have hn : pairDiscriminant (steps v) ≠ 0 := fun he => by simpa using H.mp he
      simp [decode,SupportLabel.t,SupportLabel.m,hn]
    · have he := H.mpr rfl
      simp [decode,SupportLabel.t,SupportLabel.m,he]
  | single b =>
    cases b <;> simp [decode,SupportLabel.t,SupportLabel.m,SupportLabel.c]

/-- A nondegenerate tetrahedron has at most one of the nine types. -/
theorem geometric_label_unique (v : Face → Point) (hv : AffineIndependent ℝ v)
    {a b : SupportLabel} (ha : a.Holds v) (hb : b.Holds v) : a=b := by
  have A := SupportLabel.signature v hv a ha
  have B := SupportLabel.signature v hv b hb
  have hm : a.m=b.m := A.2.1.symm.trans B.2.1
  have hc : a.c=b.c := A.2.2.symm.trans B.2.2
  have hn : 0<a.m := by cases a <;> simp [SupportLabel.m]
  have hcard : 0<(winSet (points v) (certificate v)).card := by rw [A.2.1]; exact hn
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hcard
  have ht := (A.1 k hk).symm.trans (B.1 k hk)
  calc
    a = decode v a.t a.m a.c := (decode_held ha).symm
    _ = decode v b.t b.m b.c := by rw [ht,hm,hc]
    _ = b := decode_held hb

/-- A tetrahedron has one of the nine types if and only if one of the nine conditions of
`nineGeometricTypes` holds. -/
theorem exists_label_iff_nine (v : Face → Point) :
    (∃ l : SupportLabel, l.Holds v) ↔ nineGeometricTypes v := by
  constructor
  · rintro ⟨l,h⟩
    unfold nineGeometricTypes
    cases l with
    | interior k =>
      fin_cases k
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    | triangle b => cases b <;> simp only [SupportLabel.Holds] at h <;> tauto
    | pair b => cases b <;> simp only [SupportLabel.Holds] at h <;> tauto
    | single b => cases b <;> simp only [SupportLabel.Holds] at h <;> tauto
  · rintro (h|h|h|h|h|h|h|h|h)
    · exact ⟨.interior 0,h⟩
    · exact ⟨.interior 1,h⟩
    · exact ⟨.interior 2,h⟩
    · exact ⟨.triangle false,h⟩
    · exact ⟨.triangle true,h⟩
    · exact ⟨.pair true,h⟩
    · exact ⟨.pair false,h⟩
    · exact ⟨.single true,h⟩
    · exact ⟨.single false,h⟩

/-- A nondegenerate tetrahedron has four contacts, that is, some maximizing order of its outward
area vectors has all four partial sums on the least enclosing sphere, if and only if it has exactly
one of the nine types listed at `SupportLabel`. -/
theorem four_on_iff_unique_geometric_label (v : Face → Point) (hv : AffineIndependent ℝ v) :
    FourOn v ↔ ∃! l : SupportLabel, l.Holds v := by
  rw [four_on_iff_nineGeometricTypes v hv, ← exists_label_iff_nine]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,h,fun y hy => geometric_label_unique v hv hy h⟩
  · rintro ⟨l,h,_⟩
    exact ⟨l,h⟩

end HearingTetrahedra.ContactTypes
