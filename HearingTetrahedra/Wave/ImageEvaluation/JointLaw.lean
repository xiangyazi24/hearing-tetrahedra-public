import HearingTetrahedra.Wave.ImageEvaluation.NormalForm

/-!
# The joint law of the first delay and the total delay

After all marks but the first two have been replaced, the law of the delays is the product of
the prescribed laws and a function of the first delay and the total delay. This function is
smooth with compact support, and its integrals are those of the given law.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m r : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The law with joint density `g` of the first delay and the total delay and with independent
prescribed laws of the delays after the marks that follow the first two. The second delay is
determined by the others. -/
def productLaw (g : ℝ × ℝ → ℝ) (κ : Fin r → ℝ → ℝ) (s : Fin (r + 2) → ℝ) : ℝ :=
  g (s 0, ∑ j, s j) * ∏ l, κ l (s l.succ.succ)

/-- The delay vector with first delay `p.1`, total delay `p.2` and later delays `c`. -/
def delayPoint (c : Fin r → ℝ) (p : ℝ × ℝ) : Fin (r + 2) → ℝ :=
  Fin.cons p.1 (Fin.cons (p.2 - p.1 - ∑ l, c l) c)

/-- The first delay of the vector. -/
theorem delayPoint_zero (c : Fin r → ℝ) (p : ℝ × ℝ) : delayPoint c p 0 = p.1 := rfl

/-- The later delays of the vector. -/
theorem delayPoint_later (c : Fin r → ℝ) (p : ℝ × ℝ) (l : Fin r) :
    delayPoint c p l.succ.succ = c l := by
  simp [delayPoint]

/-- The total delay of the vector. -/
theorem sum_delayPoint (c : Fin r → ℝ) (p : ℝ × ℝ) : ∑ j, delayPoint c p j = p.2 := by
  simp only [Fin.sum_univ_succ, delayPoint, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The delay vector depends smoothly on the first delay and the total delay. -/
theorem contDiff_delayPoint (c : Fin r → ℝ) : ContDiff ℝ ∞ (delayPoint c) := by
  refine contDiff_pi.mpr fun j => ?_
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [delayPoint, Fin.cons_zero]
    fun_prop
  · simp only [delayPoint, Fin.cons_succ, Fin.cons_zero]
    fun_prop
  · simp only [delayPoint, Fin.cons_succ]
    fun_prop

/-- The first delay and the total delay are recovered from the delay vector. -/
theorem isClosedEmbedding_delayPoint (c : Fin r → ℝ) :
    Topology.IsClosedEmbedding (delayPoint c) :=
  Function.LeftInverse.isClosedEmbedding
    (f := fun s : Fin (r + 2) → ℝ => (s 0, ∑ j, s j))
    (fun p => Prod.ext (delayPoint_zero c p) (sum_delayPoint c p)) (by fun_prop)
    (contDiff_delayPoint c).continuous

/-- A law that factors at the first index is a product law with a smooth joint density. -/
theorem exists_productLaw {κ : Fin r → ℝ → ℝ} (hκ1 : ∀ l, ∫ t, κ l t = 1)
    {Ψ : (Fin (r + 2) → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ)
    (h : Factors κ 0 Ψ) : ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ p ∈ tsupport g, ∃ s ∈ tsupport Ψ, (s 0, ∑ j, s j) = p) ∧ Ψ = productLaw g κ := by
  have h1 (l) : ∃ t, κ l t ≠ 0 := by
    by_contra! hn
    have := hκ1 l
    simp [hn] at this
  choose c hc0 using h1
  obtain ⟨b, h2, h3⟩ := h
  have hne : ∏ l, κ l (c l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hc0 l
  have hemb := isClosedEmbedding_delayPoint c
  have hsub : tsupport (fun p => Ψ (delayPoint c p) * (∏ l, κ l (c l))⁻¹) ⊆
      delayPoint c ⁻¹' tsupport Ψ := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport _).preimage hemb.continuous)
    exact subset_tsupport _ fun h0 => hp (by simp [h0])
  refine ⟨fun p => Ψ (delayPoint c p) * (∏ l, κ l (c l))⁻¹,
    (hΨ.comp (contDiff_delayPoint c)).mul contDiff_const,
    (hc.comp_isClosedEmbedding hemb).mul_right,
    fun p hp => ⟨_, hsub hp, Prod.ext (delayPoint_zero c p) (sum_delayPoint c p)⟩, ?_⟩
  funext s
  have h4 : Finset.univ.filter (fun l : Fin r => 0 ≤ (l : ℕ)) = Finset.univ :=
    Finset.filter_true_of_mem fun l _ => Nat.zero_le _
  have h5 : b (delayPoint c (s 0, ∑ j, s j)) = b s := by
    apply h3
    · intro j hj
      have : j = 0 := Fin.ext (Nat.le_zero.mp hj)
      rw [this, delayPoint_zero]
    · rw [sum_delayPoint]
  rw [productLaw, h2, h2, h4, h5]
  simp only [delayPoint_later]
  field_simp

/-- Integration over all delays with the total delay as second variable. -/
private theorem integral_delays_eq {G : (Fin (r + 2) → ℝ) → ℂ} (hG : Continuous G)
    (hc : HasCompactSupport G) :
    ∫ s, G s = ∫ q : ℝ × (Fin r → ℝ), ∫ S, G (delayPoint q.2 (q.1, S)) := by
  let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 2) => ℝ) 0).symm
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
  have h1 : MeasurePreserving e1 := (volume_preserving_piFinSuccAbove _ 0).symm
  have h2 : MeasurePreserving e2 := (volume_preserving_piFinSuccAbove _ 0).symm
  have he1 (q : ℝ × (Fin (r + 1) → ℝ)) : e1 q = Fin.cons q.1 q.2 := by
    simp only [e1, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    rfl
  have he2 (q : ℝ × (Fin r → ℝ)) : e2 q = Fin.cons q.1 q.2 := by
    simp only [e2, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
    rfl
  let H : (ℝ × (Fin r → ℝ)) × ℝ → ℂ := fun q => G (Fin.cons q.1.1 (Fin.cons q.2 q.1.2))
  have hemb : Topology.IsClosedEmbedding fun q : (ℝ × (Fin r → ℝ)) × ℝ =>
      (Fin.cons q.1.1 (Fin.cons q.2 q.1.2) : Fin (r + 2) → ℝ) := by
    refine Function.LeftInverse.isClosedEmbedding
      (f := fun s : Fin (r + 2) → ℝ => ((s 0, fun l : Fin r => s l.succ.succ), s 1)) ?_
      (by fun_prop) ?_
    · intro q
      rfl
    · refine continuous_pi fun j => ?_
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simp only [Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ, Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ]
        fun_prop
  have hH : Integrable H :=
    (hG.comp hemb.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding hemb)
  have h3 : MeasurePreserving (fun q : (ℝ × (Fin r → ℝ)) × ℝ =>
      ((q.1.1, (q.2, q.1.2)) : ℝ × (ℝ × (Fin r → ℝ)))) := by
    have a1 := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := Fin r → ℝ) (γ₁ := ℝ)
    have a2 : MeasurePreserving (Prod.swap : (Fin r → ℝ) × ℝ → ℝ × (Fin r → ℝ)) :=
      Measure.measurePreserving_swap
    exact ((MeasurePreserving.id (MeasureTheory.volume : Measure ℝ)).prod a2).comp a1
  have h4 := (h1.comp ((MeasurePreserving.id (MeasureTheory.volume : Measure ℝ)).prod h2)).comp h3
  have h5 : ∫ q, H q = ∫ s, G s := by
    have h6 : MeasurePreserving (fun q : (ℝ × (Fin r → ℝ)) × ℝ =>
        (Fin.cons q.1.1 (Fin.cons q.2 q.1.2) : Fin (r + 2) → ℝ)) := by
      convert h4 using 1
      funext q
      simp only [Function.comp_apply, Prod.map, id, he1, he2]
    exact h6.integral_comp hemb.measurableEmbedding G
  rw [← h5, Measure.volume_eq_prod, integral_prod _ hH]
  congr 1
  funext q
  rw [← integral_sub_right_eq_self (fun u => H (q, u)) (q.1 + ∑ l, q.2 l)]
  congr 1
  funext S
  simp only [H, delayPoint]
  congr 3
  ring

/-- The joint density of a product law is the joint law of the first delay and the total
delay. -/
theorem integral_productLaw {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {κ : Fin r → ℝ → ℝ} (hκ : ∀ l, ContDiff ℝ ∞ (κ l)) (hκ1 : ∀ l, ∫ t, κ l t = 1)
    (hc : HasCompactSupport (productLaw g κ)) {F : ℝ → ℝ → ℂ}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∫ s, (productLaw g κ s : ℂ) * F (s 0) (∑ l, s l) =
      ∫ p : ℝ × ℝ, (g p : ℂ) * F p.1 p.2 := by
  have hP : Continuous (productLaw g κ) := by
    unfold productLaw
    exact (hg.continuous.comp (by fun_prop)).mul
      (continuous_finsetProd _ fun l _ => (hκ l).continuous.comp (by fun_prop))
  rw [integral_delays_eq (G := fun s => (productLaw g κ s : ℂ) * F (s 0) (∑ l, s l))
    ((Complex.continuous_ofReal.comp hP).mul (hF.comp (f := fun s : Fin (r + 2) → ℝ =>
      (s 0, ∑ l, s l)) (by fun_prop))) ((hc.comp_left (g := Complex.ofReal) rfl).mul_right)]
  have h1 : ∫ c : Fin r → ℝ, ((∏ l, κ l (c l) : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, integral_fintype_prod_volume_eq_prod (fun l t => κ l t)]
    simp [hκ1]
  have h2 : Integrable fun p : ℝ × ℝ => (g p : ℂ) * F p.1 p.2 :=
    ((Complex.continuous_ofReal.comp hg.continuous).mul hF).integrable_of_hasCompactSupport
      ((hgc.comp_left (g := Complex.ofReal) rfl).mul_right)
  have h3 (q : ℝ × (Fin r → ℝ)) :
      ∫ S, (productLaw g κ (delayPoint q.2 (q.1, S)) : ℂ) *
        F (delayPoint q.2 (q.1, S) 0) (∑ l, delayPoint q.2 (q.1, S) l) =
      (∫ S, (g (q.1, S) : ℂ) * F q.1 S) * ((∏ l, κ l (q.2 l) : ℝ) : ℂ) := by
    rw [← integral_mul_const]
    congr 1
    funext S
    simp only [productLaw, delayPoint_zero, sum_delayPoint, delayPoint_later]
    push_cast
    ring
  simp only [h3]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun a => ∫ S, (g (a, S) : ℂ) * F a S)
    (fun c : Fin r → ℝ => ((∏ l, κ l (c l) : ℝ) : ℂ)), h1, mul_one, Measure.volume_eq_prod,
    integral_prod _ h2]

/-- The normal form near a section. A trace whose law has a mark in every window agrees up to rapid
decay with every trace whose law is the product of the prescribed laws of the later delays and of
the joint law of the first delay and the total delay. -/
theorem RaySection.normal_form (X : RaySection v L) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v)) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) (W : WindowData r) (hsep : X.Separates W.U W.η)
    (hD : Admissible L W.η ε W.D) {κ : Fin r → ℝ → ℝ} (hκ : ∀ l, ContDiff ℝ ∞ (κ l))
    (hκc : ∀ l, HasCompactSupport (κ l)) (hκ1 : ∀ l, ∫ t, κ l t = 1)
    (hκJ : ∀ l, tsupport (κ l) ⊆ W.J l) (hm : r ≤ m) {Φ : (Fin (m + 2) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (hclear : Clear W.V W.D (tsupport Φ))
    {w : MarkedPoint (m + 1) → ℝ} (hw : X.Realizes ε Φ w) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W.D ∧
      HasCompactSupport (productLaw g κ) ∧ tsupport (productLaw g κ) ⊆ W.stage 0 ∧
      (∀ F : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
        ∫ s, (Φ s : ℂ) * F (s 0) (∑ l, s l) = ∫ p : ℝ × ℝ, (g p : ℂ) * F p.1 p.2) ∧
      ∀ w', X.Realizes ε (productLaw g κ) w' →
        RapidDecay fun k => dirichletTrace B w k - dirichletTrace B w' k := by
  obtain ⟨Φ₁, a1, a2, a3, a4, a5⟩ := X.exists_minimal_law forbidden hv B hiso W.open_V
    (hsep.mono W.V_subset) hD hm Φ hΦ hc hclear
  obtain ⟨w₁, hw₁⟩ := X.exists_realizes (hsep.mono W.V_subset) hD a1 a2 a3
  obtain ⟨Ψ, b1, b2, b3, b4, b5, b6⟩ := X.exists_product_law forbidden hv B hiso W hsep hD hκ hκc
    hκ1 hκJ a1 a2 (W.clear_subset_stage a3) hw₁ r le_rfl
  rw [Nat.sub_self] at b3 b5
  obtain ⟨g, c1, c2, c3, rfl⟩ := exists_productLaw hκ1 b1 b2 b5
  refine ⟨g, c1, c2, fun p hp => ?_, b2, b3, fun F hF => ?_, fun w' h' => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := c3 p hp
    exact (b3 hs).2.1
  · rw [a4 F hF, b4 F hF, integral_productLaw c1 c2 hκ hκ1 b2 hF]
  · refine rapidDecay_of_eq ((a5 w w₁ hw hw₁).add (b6 w' h')) fun k => ?_
    ring

end HearingTetrahedra.Wave.ImageEvaluation
