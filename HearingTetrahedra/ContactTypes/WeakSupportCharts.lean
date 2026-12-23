import HearingTetrahedra.ContactTypes.OrderTransport

/-!
# Normal forms for a selected weak support

The witness row need not have four contacts. The geometric data retain its minimizing
weights.

Weak-support cuts and charts.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Each unordered pair of distinct vertices is separated by one or two forward
steps after choosing which endpoint is the cyclic cut. -/
theorem cyclic_segment (a b : Face) (hne : a ≠ b) :
    ∃ r d : Face, (d=1 ∨ d=2) ∧ ((r=a ∧ r+d=b) ∨ (r=b ∧ r+d=a)) := by
  let δ := b-a
  have hδ : a+δ=b := by dsimp [δ]; abel
  have cases4 (j : Face) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
  rcases cases4 δ with h | h | h | h
  · exact False.elim (hne (by simpa only [h,add_zero] using hδ))
  · exact ⟨a,1,Or.inl rfl,Or.inl ⟨rfl,h ▸ hδ⟩⟩
  · exact ⟨a,2,Or.inr rfl,Or.inl ⟨rfl,h ▸ hδ⟩⟩
  · refine ⟨b,1,Or.inl rfl,Or.inr ⟨rfl,?_⟩⟩
    rw [← hδ,h,add_assoc,show (3+1:Face)=0 by decide,add_zero]

/-- The three-positive support, cut just after its zero, gives
a positive triangle and the first closed insertion guard. -/
theorem triangle_chart_of_omission (v : Face → Point) (k : Fin 3) (j : Face)
    (hz : (certificate v k).weight j=0)
    (hp : ∀ i, i≠j → 0 < (certificate v k).weight i) :
    ∃ (σ : Equiv.Perm Face) (O : Point),
      let X := steps v (σ 0)
      let Z := X + steps v (σ 1)
      let Y := -steps v (σ 2)
      CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O (certificate v k).radius ∧
      ‖Y-O‖ ≤ (certificate v k).radius := by
  let p := points v k
  let r : Face := j+1
  let h := certificate v k
  have bal : steps v 0+steps v 1+steps v 2+steps v 3=0 := by
    have H := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa only [steps,Equiv.refl_apply,toLp_add,toLp_zero] using H
  have inc := cycle_increment (steps v) bal k
  let b := rowAtStart p (steps v) (cycleFaces k) inc r h
  have e : r+3=j := by
    dsimp [r]
    rw [add_assoc,show (1+3:Face)=0 by decide,add_zero]
  have hz' : h.weight (r+3)=0 := e.symm ▸ hz
  have hp' (i : Fin 3) : 0 < h.weight (r+i.castSucc) := by
    apply hp
    rw [←e]
    intro he
    have bad : i.castSucc=(3:Face) := add_left_cancel he
    fin_cases i <;> contradiction
  exact ⟨chartFaces (cycleFaces k) r,_,three_at_start p (steps v) (cycleFaces k)
    inc r h hz' hp', b.encloses 3⟩

/-- Two supported positions of a row are a unit-weight midpoint after
cutting at one endpoint; the second endpoint is a singleton or a pair sum. -/
theorem diameter_chart_of_pair (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (a b : Face) (hne : a≠b)
    (ha : 0<(certificate v k).weight a) (hb : 0<(certificate v k).weight b)
    (hz : ∀ i, i≠a → i≠b → (certificate v k).weight i=0) :
    ∃ (σ : Equiv.Perm Face) (d : Face) (w : Row (supportChart (steps v) σ)),
      (d=1 ∨ d=2) ∧ w.radius=(certificate v k).radius ∧
      w.weight 0=1/2 ∧ w.weight d=1/2 ∧ (∀ i, i≠0 → i≠d → w.weight i=0) ∧
      mean (supportChart (steps v) σ) w.weight=(1/2:ℝ) • supportChart (steps v) σ d ∧
      w.radius=‖supportChart (steps v) σ d‖/2 := by
  let h := certificate v k
  let p := points v k
  have bal : steps v 0+steps v 1+steps v 2+steps v 3=0 := by
    have H := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa only [steps,Equiv.refl_apply,toLp_add,toLp_zero] using H
  have inc := cycle_increment (steps v) bal k
  obtain ⟨r,d,hd,he⟩ := cyclic_segment a b hne
  let σ := chartFaces (cycleFaces k) r
  let q := supportChart (steps v) σ
  let w := rowAtStart p (steps v) (cycleFaces k) inc r h
  have h0 : 0 < w.weight 0 := by
    change 0 < (certificate v k).weight (r+0)
    rw [add_zero]
    rcases he with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> assumption
  have ht : 0 < w.weight d := by
    change 0 < (certificate v k).weight (r+d)
    rcases he with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> assumption
  have ez (i : Face) (hi : i≠0) (hi' : i≠d) : w.weight i=0 := by
    have hr : r+i≠r := fun H => hi (add_left_cancel (H.trans (add_zero r).symm))
    have hs : r+i≠r+d := fun H => hi' (add_left_cancel H)
    change (certificate v k).weight (r+i)=0
    rcases he with ⟨e,f⟩|⟨e,f⟩
    · exact hz _ (e ▸ hr) (f ▸ hs)
    · exact hz _ (f ▸ hs) (e ▸ hr)
  have q0 : q 0=0 := rfl
  have dr : d≠0 := by rcases hd with e|e <;> rw [e] <;> decide
  have d0 : q d≠0 := by
    have E := chart_at_start p (steps v) (cycleFaces k) inc r d
    change q d = p (r+d)-p r at E
    rw [E]
    apply sub_ne_zero.mpr
    apply (points_affineIndependent v hv k).injective.ne
    exact fun H => dr (add_left_cancel (H.trans (add_zero r).symm))
  have mass : w.weight 0+w.weight d=1 := by
    have m := w.simplex.2
    rw [Fin.sum_univ_four] at m
    rcases hd with e|e <;> subst d
    · rw [ez 2 (by decide) (by decide),ez 3 (by decide) (by decide),add_zero,add_zero] at m
      exact m
    · rw [ez 1 (by decide) (by decide),ez 3 (by decide) (by decide),add_zero,add_zero] at m
      exact m
  have M : mean q w.weight=w.weight d • q d := by
    unfold mean
    rw [Fin.sum_univ_four,q0,smul_zero,zero_add]
    rcases hd with e|e <;> subst d
    · rw [ez 2 (by decide) (by decide),ez 3 (by decide) (by decide),zero_smul,zero_smul,add_zero,add_zero]
    · rw [ez 1 (by decide) (by decide),ez 3 (by decide) (by decide),zero_smul,zero_smul,zero_add,add_zero]
  have B0 : ‖(0:Point)-mean q w.weight‖=w.radius := q0 ▸ w.touches 0 h0
  obtain ⟨ht2,hm,hr⟩ := segment_weights d0 ht.le (by linarith) M B0 (w.touches d ht)
  exact ⟨σ,d,w,hd,rfl,by linarith,ht2,ez,hm,hr⟩

end HearingTetrahedra.ContactTypes
