import HearingTetrahedra.Wave.FirstArrival.OrdinaryAngleGuards
import HearingTetrahedra.FirstActive.CollinearSection
import HearingTetrahedra.FirstActive.PlanarHingesBase
import HearingTetrahedra.FirstActive.NonDiametral
import Mathlib.Tactic

/-! # The right end of a collinear active minimizer -/

noncomputable section

open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths HearingTetrahedra.CumulativeOrders
open HearingTetrahedra.FirstActive
open Matrix WithLp
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.FirstArrival

/-- The order of the two feet is immaterial for a shortest opposite chord. -/
theorem swapOppositeFeet {v : Face → Point} {X Y : Point}
    (h : OppositeFeet v X Y) : OppositeFeet v Y X := by
  refine ⟨h.inside_right,h.inside_left,?_,?_,?_,?_,?_,?_⟩
  · rw [h.opposite, Finset.card_compl, Fintype.card_fin, h.pair]
  · rw [h.opposite, compl_compl]
  · rw [dist_comm Y X,h.distance]
  · intro Y' hY' X' hX'
    rw [dist_comm Y X, dist_comm Y' X']
    exact h.minimal X' hX' Y' hY'
  · intro u hu
    rw [show X - Y = -(Y - X) by abel,inner_neg_right,h.normal_right u hu,neg_zero]
  · intro u hu
    rw [show X - Y = -(Y - X) by abel,inner_neg_right,h.normal_left u hu,neg_zero]

private theorem cosine_nonpos_implies_grad_nonneg {v : Face → Point}
    (hv : AffineIndependent ℝ v) {i j : Face}
    (h : Real.cos (dihedral v i j) ≤ 0) : 0 ≤ ⟪grad v i,grad v j⟫ := by
  have hi := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)
  have hj := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv j)
  rw [cos_dihedral_grad hv] at h
  have hh := (div_le_iff₀ (mul_pos hi hj)).mp h
  linarith

/-- At a minimizing collinear active cycle supported on a shortest opposite
chord, the end opposite the active opening must be right. An acute end
can be split directly; an obtuse end is itself active, and then the
nondiametral condition forces the other end to admit the split. -/
theorem collinear_minimizer_complement_right {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hn : NonDiametral v)
    {t : Triple} (hmin : CycleMinimizer v t)
    {a b c d : Face} (f : Four a b c d) {X Y : Point}
    (hfeet : OppositeFeet v X Y) (hact : ActiveEdge v a b)
    (hXa : a ∈ faces v X) (hXb : b ∈ faces v X)
    (cornerX : ∃ i : Fin 3, corner t i = X)
    (cornerY : ∃ i : Fin 3, corner t i = Y)
    (onChord : ∀ i : Fin 3, corner t i ∈ segment ℝ X Y) :
    dihedral v c d = Real.pi / 2 := by
  have hc : Real.cos (dihedral v c d) ≤ 0 := by
    by_contra! hpos
    obtain ⟨p,q,φ,ψ,r,s,hsplit⟩ := acuteEndSplit_exists hv f hact hfeet hXa hXb hpos
    exact collinear_acuteEnd_not_cycleMinimizer' hv hmin hsplit cornerX cornerY onChord
  rcases lt_or_eq_of_le hc with hneg | hzero
  · exfalso
    have hYact := activeEdge_of_cos_certificate hv f.cd (Or.inl hneg)
    have hXacute : 0 < Real.cos (dihedral v a b) := by
      by_contra! hnon
      let σ := Four.permutation f
      have e0 : σ 0 = a := rfl
      have e1 : σ 1 = b := rfl
      have e2 : σ 2 = c := rfl
      have e3 : σ 3 = d := rfl
      apply hn.not_opposite_nonneg hv σ
      · simpa only [e0, e1, e2, e3,
          outwardGradient,toLp_ofLp,inner_neg_left,inner_neg_right,neg_neg] using
          cosine_nonpos_implies_grad_nonneg hv hnon
      · simpa only [e0, e1, e2, e3,
          outwardGradient,toLp_ofLp,inner_neg_left,inner_neg_right,neg_neg] using
          cosine_nonpos_implies_grad_nonneg hv hc
    have hXfaces : faces v X = {a,b} :=
      faces_eq_pair_of_card_le_two f.ab hfeet.pair.le hXa hXb
    have hcompl : ({a,b} : Finset Face)ᶜ = {c,d} := by
      ext i
      rcases four_label_cases f i with rfl|rfl|rfl|rfl <;>
        simp [f.ab,f.ac,f.ad,f.bc,f.bd,f.cd,Ne.symm f.ab,Ne.symm f.ac,Ne.symm f.ad,
          Ne.symm f.bc,Ne.symm f.bd,Ne.symm f.cd]
    have hYfaces : faces v Y = {c,d} := by rw [hfeet.opposite,hXfaces,hcompl]
    have hYc : c ∈ faces v Y := by rw [hYfaces]; simp
    have hYd : d ∈ faces v Y := by rw [hYfaces]; simp
    have f' : Four c d a b := ⟨f.cd,f.ac.symm,f.bc.symm,f.ad.symm,f.bd.symm,f.ab⟩
    obtain ⟨p,q,φ,ψ,r,s,hsplit⟩ := acuteEndSplit_exists hv f' hYact
      (swapOppositeFeet hfeet) hYc hYd hXacute
    exact collinear_acuteEnd_not_cycleMinimizer' hv hmin hsplit cornerY cornerX
      (fun i => by rw [segment_symm]; exact onChord i)
  · have hangle := dihedral_mem_Ioo v hv c d f.cd
    apply Real.strictAntiOn_cos.injOn
    · exact ⟨hangle.1.le,hangle.2.le⟩
    · constructor <;> linarith [Real.pi_pos]
    · rw [hzero, Real.cos_pi_div_two]

end HearingTetrahedra.Wave.FirstArrival
