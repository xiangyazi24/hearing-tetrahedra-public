import HearingTetrahedra.CrossMoment.BridgeReadingTransport
import HearingTetrahedra.CrossMoment.OUExitLimit
import Mathlib.Probability.Independence.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped NNReal RealInnerProductSpace Topology
namespace HearingTetrahedra.CrossMoment.BridgeWedgeReading
open BridgeReadingTransport BridgeLaw

/-- Product of two Brownian copies. Independence is proved on the
countable panel, not asserted on an uncountable function space. -/
theorem pi_tape_ident {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) :
    IdentDistrib (tape (raw (axis 0)) (raw (axis 1)))
      (tape (fun t (ω : Fin 2 → Ω) => B t (ω 0)) (fun t (ω : Fin 2 → Ω) => B t (ω 1)))
      P₀ (Measure.pi (fun _ : Fin 2 => μ)) := by
  let X := fun (ω : Ω) j => B (stamp j) ω
  let μs : Fin 2 → Measure Ω := fun _ => μ
  have hm : AEMeasurable X μ := aemeasurable_pi_lambda _ fun j => hB.aemeasurable _
  have hX : HasLaw X (μ.map X) μ := ⟨hm,rfl⟩
  have hs (i : Fin 2) : IdentDistrib (fun ω j => raw (axis i) (stamp j) ω)
      (fun (ω : Fin 2 → Ω) => X (ω i)) P₀ (Measure.pi μs) := by
    have h := panel_ident (raw_pre (axis_unit i)) hB stamp
    have h' := hX.comp (measurePreserving_eval μs i).hasLaw
    exact ⟨h.aemeasurable_fst,h'.aemeasurable,h.map_eq.trans h'.map_eq.symm⟩
  let g := fun f : ℝ≥0 → ℝ => fun j : J => f (stamp j)
  have hg : Measurable g := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have ho : ⟪axis 0,axis 1⟫=0 := by rw [inner_axis]; simp [axis,direction]
  have hind := iIndepFun_pi (μ:=μs) (X:=fun _ => X) (fun _ => hm)
  exact (hs 0).prodMk (hs 1) ((raw_indep _ _ ho).comp hg hg) (hind.indepFun (show (0:Fin 2) ≠ 1 by decide))

/-- A continuous closed scalar path attains the doubled dyadic supremum,
even though the finite path reading omits the terminal sample. -/
theorem dyadic_high_attained (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1)) (hend : f 1=f 0) :
    IsGreatest (f '' Icc 0 1) (⨆ n : ℕ, ⨆ j : Fin (2^n), f (OUExitLimit.node n j.val)) := by
  classical
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hc
  let L := fun n : ℕ => ⨆ j : Fin (2^n), f (OUExitLimit.node n j.val)
  have hL (n : ℕ) : L n ≤ f u := by
    let : Nonempty (Fin (2^n)) := ⟨⟨0,by positivity⟩⟩
    apply ciSup_le; intro j; exact (isMaxOn_iff.mp hmax) _ (OUExitLimit.node_mem n j.val j.isLt.le)
  have hb : BddAbove (range L) := ⟨f u,by rintro _ ⟨n,rfl⟩; exact hL n⟩
  have hgrid (n : ℕ) (j : Fin (2^n)) : f (OUExitLimit.node n j.val) ≤ ⨆ k, L k :=
    (le_ciSup (Set.finite_range (fun j : Fin (2^n) => f (OUExitLimit.node n j.val))).bddAbove j).trans (le_ciSup hb n)
  have he : (⨆ n, L n) = f u := by
    apply le_antisymm (ciSup_le hL)
    by_contra! hlt
    have hneg : (⨆ k,L k)-f u<0 := sub_neg.mpr hlt
    obtain ⟨N,hN⟩ := OUExitLimit.detects_negative (continuousOn_const.sub hc) hu hneg
    obtain ⟨j,hj,hj'⟩ := hN N le_rfl
    have H : (⨆ k,L k)<f (OUExitLimit.node N j) := sub_neg.mp hj'
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (not_lt_of_ge (hgrid N ⟨j,hj⟩)) H
    · have hn : ((2^N : ℕ) : ℝ) ≠ 0 := by positivity
      have hz := hgrid N ⟨0,by positivity⟩
      simp only [OUExitLimit.node,Nat.cast_zero,zero_div] at hz
      rw [show OUExitLimit.node N (2^N)=1 by exact div_self hn,hend] at H
      exact (not_lt_of_ge hz) H
  change IsGreatest _ (⨆ n,L n)
  rw [he]
  exact ⟨⟨u,hu,rfl⟩,by rintro _ ⟨t,ht,rfl⟩; exact (isMaxOn_iff.mp hmax) _ ht⟩

end HearingTetrahedra.CrossMoment.BridgeWedgeReading
