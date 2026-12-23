import HearingTetrahedra.ContactTypes.FaceDiameters
import HearingTetrahedra.CumulativeOrders.RadiusComparison

/-!
# Exhaustion of the four-contact leading orders

The zero belongs to a maximizing row, not necessarily to the row witnessing all four contacts.
Neither a heat label nor a positivity assumption on an uninspected row occurs in the statement.

Bidirectional nine-way case distinction.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- If the four points of an order are distinct, then the positive weight is not concentrated at one
of them. -/
theorem Row.another_positive {p : Face → Point} (h : Row p) (hp : Function.Injective p) (a : Face) :
    ∃ b, b≠a ∧ 0<h.weight b := by
  classical
  by_contra! hl
  have hz (b : Face) (hb : b≠a) : h.weight b=0 :=
    le_antisymm (hl b hb) (h.simplex.1 b)
  have ha : h.weight a=1 := by
    have he := h.simplex.2
    rwa [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun j _ hj => hz j hj)] at he
  have hmean : mean p h.weight=p a := by
    unfold mean
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun j _ hj => by rw [hz j hj,zero_smul]),
      ha,one_smul]
  have ht := h.touches a (by rw [ha]; exact zero_lt_one)
  rw [hmean,sub_self,norm_zero] at ht
  let b : Face := a+1
  have hne : b ≠ a := by dsimp [b]; fin_cases a <;> decide
  have hh := h.encloses b
  rw [hmean,←ht] at hh
  exact hne (hp (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))))

/-- The first positive coordinate exists by unit total mass. -/
theorem Row.some_positive_index {p : Face → Point} (h : Row p) : ∃ i, 0<h.weight i := by
  by_contra! hn
  have hz i := le_antisymm (hn i) (h.simplex.1 i)
  have hh := h.simplex.2
  simp [hz] at hh

/-- With two distinct known zero coordinates, exactly two coordinates are positive. -/
theorem Row.pair_of_zeros {p : Face → Point} (h : Row p) (hp : Function.Injective p)
    (u t : Face) (hne : u≠t) (hu : h.weight u=0) (ht : h.weight t=0) :
    ∃ a b, a≠b ∧ 0<h.weight a ∧ 0<h.weight b ∧ ∀ j, j≠a → j≠b → h.weight j=0 := by
  classical
  let S := Finset.univ.filter (fun j => 0<h.weight j)
  have mem (j : Face) : j∈S ↔ 0<h.weight j := by simp [S]
  obtain ⟨a,ha⟩ := h.some_positive_index
  obtain ⟨b,hba,hb⟩ := h.another_positive hp a
  have hl : 1<S.card := Finset.one_lt_card.mpr ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,hba.symm⟩
  have incl : S ⊆ (Finset.univ.erase u).erase t := by
    intro j hj
    have hj' := (mem j).mp hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro e; rw [e,ht] at hj'; exact (lt_irrefl _) hj'
    · intro e; rw [e,hu] at hj'; exact (lt_irrefl _) hj'
  have htu : t∈(Finset.univ : Finset Face).erase u := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have le := Finset.card_le_card incl
  rw [Finset.card_erase_of_mem htu,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at le
  obtain ⟨i,j,hij,eqS⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
  refine ⟨i,j,hij,(mem i).mp (by simp [eqS]),(mem j).mp (by simp [eqS]),?_⟩
  intro l hli hlj
  have nh : l∉S := by simp [eqS,hli,hlj]
  exact le_antisymm (le_of_not_gt (fun hp' => nh ((mem l).mpr hp'))) (h.simplex.1 _)

/-- A tetrahedron with at least one strict maximizing order has four contacts. -/
theorem Interior.four_on {v : Face → Point} {m : ℕ} (h : Interior v m) (hm : 0<m) : FourOn v := by
  have hc : 0<(winners v).card := by rw [h.1]; exact hm
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
  exact ⟨i,hi,fun j => (certificate v i).touches j (h.2 i hi j)⟩

/-- The nine types exhaust the tetrahedra with four contacts, given the comparisons of the radii of
the three orders for a triangle and for a diameter. -/
theorem four_on_iff_nine_of_comparisons (v : Face → Point) (hv : AffineIndependent ℝ v)
    (D : CumulativeOrders.FourDiameterComparison) (T : CumulativeOrders.FourTriangleComparison) :
    FourOn v ↔ nineGeometricTypes v := by
  constructor
  · intro h
    rcases strict_or_zero_winner h with hs | ⟨k,hk,j,hz⟩
    · unfold nineGeometricTypes; tauto
    by_cases hp : ∀ i, i≠j → 0<(certificate v k).weight i
    · have HH := weak_triangle_cases hv T h k hk j hz hp
      unfold nineGeometricTypes; tauto
    · push Not at hp
      obtain ⟨t,htj,ht⟩ := hp
      have ht0 := le_antisymm ht ((certificate v k).simplex.1 t)
      obtain ⟨a,b,hne,ha,hb,hrest⟩ := (certificate v k).pair_of_zeros
        (points_affineIndependent v hv k).injective j t htj.symm hz ht0
      obtain ⟨σ,d,w,hd,hr,_,_,_,hM,hlen⟩ :=
        diameter_chart_of_pair v hv k a b hne ha hb hrest
      rcases hd with hd|hd
      · rw [hd] at hlen
        have HH := singleton_of_maxlength hv h k hk σ (hr.symm.trans hlen)
        unfold nineGeometricTypes; tauto
      · rw [hd] at hM hlen
        have HH := pair_of_midpoint hv D h σ w hM hlen
        unfold nineGeometricTypes; tauto
  · rintro (h|h|h|h|h|h|h|h|h)
    · exact h.four_on (by decide)
    · exact h.four_on (by decide)
    · exact h.four_on (by decide)
    · exact h.four_on hv T
    · exact h.four_on hv T
    · exact h.four_on hv D
    · exact h.four_on hv D
    · exact h.four_on hv
    · exact h.four_on hv

/-- A nondegenerate tetrahedron has four contacts if and only if it has one of the nine types. -/
theorem four_on_iff_nineGeometricTypes (v : Face → Point) (hv : AffineIndependent ℝ v) :
    FourOn v ↔ nineGeometricTypes v :=
  four_on_iff_nine_of_comparisons v hv CumulativeOrders.PlanarComparison.diameter_comparison
    CumulativeOrders.PlanarComparison.triangle_comparison

end HearingTetrahedra.ContactTypes
