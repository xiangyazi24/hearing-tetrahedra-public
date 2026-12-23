import HearingTetrahedra.Wave.RowEvaluation.BandRow
import HearingTetrahedra.Wave.RowEvaluation.BandPieceChain
import HearingTetrahedra.Wave.RowEvaluation.LocalNonstationary
import HearingTetrahedra.Wave.RowEvaluation.VertexImageInvariant

/-!
# A piece of a band is one free chain

The trace of a piece is the mean over the groups of the marks of the free chains of all choices of
images. A choice that unfolds no tuple of the piece to a straight closed line is rapidly decaying.
The other choices are those of one closed ray, up to motions of the marks. There are exactly as
many of them as elements of the groups of the marks, and their chains are equal. So the piece is
one free chain, with the sign of the composite motion of the ray.
-/

noncomputable section

open Filter Function MeasureTheory Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {m : ℕ}

/-- An induction around a cycle. -/
theorem cyclic_induction {P : Fin (m + 1) → Prop} (a : Fin (m + 1)) (h0 : P a)
    (h1 : ∀ j, P j → P (j + 1)) (j : Fin (m + 1)) : P j := by
  have h (i : Fin (m + 1)) : P (a + i) := by
    induction i using Fin.induction with
    | zero => rwa [add_zero]
    | succ i ih =>
      have h2 := h1 _ ih
      rwa [add_assoc, Fin.coeSucc_eq_succ] at h2
  have h2 := h (j - a)
  rwa [add_sub_cancel] at h2

/-- The determinant of the linear part of a motion. -/
def motionDet (M : Point ≃ᵃⁱ[ℝ] Point) : ℝ :=
  LinearMap.det M.linearIsometryEquiv.toLinearEquiv.toLinearMap

/-- The determinant of a product. -/
theorem motionDet_mul (M N : Point ≃ᵃⁱ[ℝ] Point) :
    motionDet (M * N) = motionDet M * motionDet N :=
  LinearMap.det_comp M.linearIsometryEquiv.toLinearEquiv.toLinearMap
    N.linearIsometryEquiv.toLinearEquiv.toLinearMap

/-- The determinant of the identity. -/
theorem motionDet_one : motionDet 1 = 1 := LinearMap.det_id

/-- The determinant of the inverse. -/
theorem motionDet_mul_inv (M : Point ≃ᵃⁱ[ℝ] Point) : motionDet M * motionDet M⁻¹ = 1 := by
  rw [← motionDet_mul, mul_inv_cancel, motionDet_one]

/-- The determinant of an image motion. -/
theorem motionDet_imageMotion (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point) (g : I.Element) :
    motionDet (imageMotion I e g) = LinearMap.det (I.action g).toLinearEquiv.toLinearMap := by
  have h : (imageMotion I e g).linearIsometryEquiv.toLinearEquiv.toLinearMap =
      (e.linearIsometryEquiv.toLinearEquiv.symm : Point →ₗ[ℝ] Point) ∘ₗ
        (I.action g).toLinearEquiv.toLinearMap ∘ₗ
          (e.linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) := rfl
  have h2 := LinearMap.det_conj (I.action g).toLinearEquiv.toLinearMap
    e.linearIsometryEquiv.toLinearEquiv.symm
  rwa [LinearEquiv.symm_symm, ← h] at h2

/-- Motions of the marks do not change the product of the determinants of the gaps. -/
theorem prod_motionDet_conj (g M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) :
    ∏ j, motionDet (g j * M j * (g (j + 1))⁻¹) = ∏ j, motionDet (M j) := by
  simp only [motionDet_mul, Finset.prod_mul_distrib]
  rw [show ∏ j, motionDet (g (j + 1))⁻¹ = ∏ j, motionDet (g j)⁻¹ from
    Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 1))) fun j => motionDet (g j)⁻¹,
    mul_right_comm, ← Finset.prod_mul_distrib]
  simp [motionDet_mul_inv]

/-- Different elements of a group with a chamber have different motions. -/
theorem GroupBall.imageMotion_injective {q : Point} {R : ℝ} {J : Finset (Fin 4)} {I : ImageGroup}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : GroupBall v q R J I e) : Injective (imageMotion I e) := by
  intro g g' hg
  obtain ⟨U, hU⟩ := h.chamber
  obtain ⟨x, g₀, hx⟩ := hU.unique_image.exists
  have h1 := (hx g₀).mpr rfl
  have key (b : I.Element) : imageMotion I e b (e.symm (I.action g₀ x)) =
      e.symm (I.action b (I.action g₀ x)) := by
    change e.symm (I.action b (e (e.symm (I.action g₀ x)))) = _
    rw [e.apply_symm_apply]
  have h2 := DFunLike.congr_fun hg (e.symm (I.action g₀ x))
  rw [key, key] at h2
  exact action_injective hU h1 (e.symm.injective h2)

/-- The faces of a ball of a group are those through the centre. -/
theorem GroupBall.faces_eq {q : Point} {R : ℝ} {J : Finset (Fin 4)} {I : ImageGroup}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : GroupBall v q R J I e) (hR : 0 < R) :
    contactFaces v q = J := by
  ext k
  rw [mem_contactFaces]
  refine ⟨fun hk => ?_, h.centre k⟩
  by_contra hne
  exact (h.clear k hne q (Metric.mem_ball_self hR)).ne' hk

/-- A weight that is invariant in every mark is invariant under motions of all marks. -/
theorem weight_all_marks {β : Type*} {u : MarkedPoint m → β}
    {K : Fin (m + 1) → Finset (Fin 4)}
    (hinv : ∀ l, ∀ g ∈ contactGroup v (K l), ∀ z : MarkedPoint m,
      u (update z.1 l (g (z.1 l)), z.2) = u z)
    {g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} (hg : ∀ j, g j ∈ contactGroup v (K j))
    (z : MarkedPoint m) : u (fun l => g l (z.1 l), z.2) = u z := by
  classical
  have h (A : Finset (Fin (m + 1))) :
      u (fun l => if l ∈ A then g l (z.1 l) else z.1 l, z.2) = u z := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      have h1 : (fun l => if l ∈ insert a A then g l (z.1 l) else z.1 l) =
          update (fun l => if l ∈ A then g l (z.1 l) else z.1 l) a
            (g a ((fun l => if l ∈ A then g l (z.1 l) else z.1 l) a)) := by
        funext l
        by_cases hl : l = a
        · subst hl
          simp [ha]
        · simp [Finset.mem_insert, hl]
      rw [h1]
      exact (hinv a _ (hg a) (fun l => if l ∈ A then g l (z.1 l) else z.1 l, z.2)).trans ih
  simpa using h Finset.univ

/-- **One free chain for all choices of the images of a ray.** The choices that are not images of
the motions `M` under the groups of the marks have rapidly decaying chains. Then the mean over the
groups of the marks is, up to rapid decay, the chain of `M` with its sign. -/
theorem rapidDecay_mean_sub_chain {I G : Fin (m + 1) → ImageGroup}
    {e f : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point} {p q : Fin (m + 1) → Point}
    {r R : Fin (m + 1) → ℝ} {J K : Fin (m + 1) → Finset (Fin 4)}
    (hgap : ∀ j, GroupBall v (q j) (R j) (J j) (I j) (e j))
    (hmark : ∀ l, GroupBall v (p l) (r l) (K l) (G l) (f l))
    (hK0 : ∀ j, K j ⊆ J j) (hK1 : ∀ j, K (j + 1) ⊆ J j) {u : MarkedPoint m → ℂ}
    (hinv : ∀ l, ∀ g ∈ contactGroup v (K l), ∀ z : MarkedPoint m,
      u (update z.1 l (g (z.1 l)), z.2) = u z)
    {a : Fin (m + 1)} (ha : K a = ∅) {M : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point}
    (hM : ∀ j, M j ∈ contactGroup v (J j))
    (hrest : ∀ γ : ∀ j, (I j).Element,
      (¬ ∃ g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point, (∀ j, g j ∈ contactGroup v (K j)) ∧
        ∀ j, chainMotion I e γ j = g j * M j * (g (j + 1))⁻¹) →
      RapidDecay (freeChain (chainMotion I e γ) u)) :
    RapidDecay fun k => (∏ l, (Fintype.card (G l).Element : ℂ))⁻¹ *
        ∑ γ : ∀ j, (I j).Element, chainSign I γ * freeChain (chainMotion I e γ) u k -
      ((∏ j, motionDet (M j) : ℝ) : ℂ) * freeChain M u k := by
  classical
  let Good : (∀ j, (I j).Element) → Prop := fun γ =>
    ∃ g : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point, (∀ j, g j ∈ contactGroup v (K j)) ∧
      ∀ j, chainMotion I e γ j = g j * M j * (g (j + 1))⁻¹
  have hsign (γ : ∀ j, (I j).Element) (hγ : Good γ) :
      chainSign I γ = ((∏ j, motionDet (M j) : ℝ) : ℂ) := by
    obtain ⟨g, -, h⟩ := hγ
    rw [← prod_motionDet_conj g M, chainSign, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← h j, chainMotion, motionDet_imageMotion, ← (hgap j).sign_det, Complex.ofReal_intCast]
  have hchain (γ : ∀ j, (I j).Element) (hγ : Good γ) (k : ℝ) :
      freeChain (chainMotion I e γ) u k = freeChain M u k := by
    obtain ⟨g, hg, h⟩ := hγ
    rw [freeChain_move (M' := M) (C := g) (fun j x => ?_)]
    · congr 1
      funext z
      exact weight_all_marks hinv hg z
    · rw [h j]
      change g j (M j ((g (j + 1))⁻¹ (g (j + 1) x))) = _
      have h1 : (g (j + 1))⁻¹ (g (j + 1) x) = x := (g (j + 1)).symm_apply_apply x
      rw [h1]
  -- the number of good choices
  have hmem (σ : ∀ l, (G l).Element) (j : Fin (m + 1)) :
      imageMotion (G j) (f j) (σ j) ∈ contactGroup v (K j) := ((hmark j).motions _).mpr ⟨_, rfl⟩
  have hex (σ : ∀ l, (G l).Element) : ∃ γ : ∀ j, (I j).Element, ∀ j, chainMotion I e γ j =
      imageMotion (G j) (f j) (σ j) * M j *
        (imageMotion (G (j + 1)) (f (j + 1)) (σ (j + 1)))⁻¹ := by
    have h1 (j : Fin (m + 1)) := ((hgap j).motions _).mp (mul_mem (mul_mem
      (contactGroup_mono v (hK0 j) (hmem σ j)) (hM j))
      (inv_mem (contactGroup_mono v (hK1 j) (hmem σ (j + 1)))))
    choose γ hγ using h1
    exact ⟨γ, hγ⟩
  choose F hF using hex
  have hcard : (Finset.univ.filter Good).card = ∏ l, Fintype.card (G l).Element := by
    rw [← Fintype.card_pi, ← Finset.card_univ]
    refine (Finset.card_bij (fun σ _ => F σ) (fun σ _ => ?_) (fun σ _ σ' _ h => ?_)
      fun γ hγ => ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem σ, hF σ⟩
    · have key (j : Fin (m + 1)) : imageMotion (G j) (f j) (σ j) =
          imageMotion (G j) (f j) (σ' j) := by
        induction j using cyclic_induction a with
        | h0 =>
          have h1 := hmem σ a
          have h2 := hmem σ' a
          rw [ha] at h1 h2
          rw [eq_one_of_mem_empty h1, eq_one_of_mem_empty h2]
        | h1 j ih =>
          have h1 := (hF σ j).symm.trans ((congrFun (congrArg (chainMotion I e) h) j).trans
            (hF σ' j))
          rw [ih] at h1
          exact inv_injective (mul_left_cancel h1)
      exact funext fun j => (hmark j).imageMotion_injective (key j)
    · obtain ⟨-, g, hg, h⟩ := Finset.mem_filter.mp hγ
      choose σ hσ using fun j => ((hmark j).motions _).mp (hg j)
      refine ⟨σ, Finset.mem_univ _, funext fun j => (hgap j).imageMotion_injective ?_⟩
      have h1 := hF σ j
      rw [hσ, hσ, ← h j] at h1
      exact h1
  have hne : (∏ l, (Fintype.card (G l).Element : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrapid : RapidDecay fun k => (∏ l, (Fintype.card (G l).Element : ℂ))⁻¹ *
      ∑ γ ∈ Finset.univ.filter (fun γ => ¬ Good γ),
        chainSign I γ * freeChain (chainMotion I e γ) u k :=
    rapidDecay_const_mul _ (RapidDecay.sum _ fun γ hγ =>
      rapidDecay_const_mul _ (hrest γ (Finset.mem_filter.mp hγ).2))
  refine (congrArg RapidDecay (funext fun k => ?_)).mp hrapid
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Good]
  have h1 : ∑ γ ∈ Finset.univ.filter Good, chainSign I γ * freeChain (chainMotion I e γ) u k =
      (∏ l, (Fintype.card (G l).Element : ℂ)) *
        (((∏ j, motionDet (M j) : ℝ) : ℂ) * freeChain M u k) := by
    rw [Finset.sum_congr rfl fun γ hγ => by
      rw [hsign γ (Finset.mem_filter.mp hγ).2, hchain γ (Finset.mem_filter.mp hγ).2 k],
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_prod]
  rw [h1, mul_add, inv_mul_cancel_left₀ hne]
  ring

end HearingTetrahedra.Wave.RowEvaluation
