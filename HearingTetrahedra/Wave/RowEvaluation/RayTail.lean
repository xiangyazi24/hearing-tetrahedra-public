import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import HearingTetrahedra.Wave.LocalModel.WedgeGeometry
import HearingTetrahedra.Wave.RowEvaluation.MirrorTurn
import HearingTetrahedra.Wave.RowEvaluation.UnfoldedRay

/-!
# The part of a retraced ray after the active edge

The part of the ray after the edge is divided into gaps. Every gap has a local model in a ball
around its first point, and the images unfold the gaps to a straight ray. The gaps are added one
by one, starting with the last one.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The tetrahedron and the placed model agree in the ball of radius `R` about `x`. -/
def AgreesNear (v : Fin 4 → Point) (W : WaveModel) (e : Point ≃ᵃⁱ[ℝ] Point) (x : Point)
    (R : ℝ) : Prop :=
  (tetrahedronInterior v : Set Point) ∩ Metric.ball x R = W.placedDomain e ∩ Metric.ball x R

/-- The data of finitely many gaps that lead from the parameter `T` of the ray `P` to its parameter
`L - X`. Here `y` is the path in the tetrahedron, `M` is the motion of the closed path, `p` is the
last point, `μ` is a margin for the balls, and the gaps start at least at the times in `τ`. -/
structure Tail (v : Fin 4 → Point) (P y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point) (p : Point)
    (L X μ : ℝ) (τ : Set ℝ) (r : ℕ) (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ) (x : Fin (r + 1) → Point)
    (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop where
  /-- The gaps unfold to the ray. -/
  unfolds : UnfoldsTo P r W e g a x G T
  /-- The last point. -/
  last : x (Fin.last r) = p
  /-- The motion of the closed path. -/
  turn : ∀ z, motionFrom G r W e g (Fin.last r) z = M z
  /-- The product of the signs. -/
  sign : pathSign W g = 1
  /-- The sum of the delays. -/
  total : T + ∑ j, a j = L - X
  /-- The local models. -/
  agree : ∀ j : Fin r, AgreesNear v (W j) (e j) (x j.castSucc) (a j + μ)
  /-- The points lie on the path. -/
  places : ∀ j : Fin r, x j.castSucc = y (L - ∑ i ∈ Finset.Ici j, a i)
  /-- The times at which gaps start. -/
  times : ∀ t ∈ τ, ∃ j : Fin r, L - ∑ i ∈ Finset.Ici j, a i = t

variable {v : Fin 4 → Point} {P y : ℝ → Point} {M : Point ≃ᵃⁱ[ℝ] Point} {p : Point}
  {L X μ : ℝ} {τ : Set ℝ}

/-- There are gaps from the parameter `T` with the motion `G` to the end. -/
def HasTail (v : Fin 4 → Point) (P y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point) (p : Point)
    (L X μ : ℝ) (τ : Set ℝ) (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop :=
  ∃ (r : ℕ) (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ) (x : Fin (r + 1) → Point),
      Tail v P y M p L X μ τ r W e g a x G T

/-- The end of the path. -/
theorem hasTail_end (h : M p = P (L - X)) : HasTail v P y M p L X μ ∅ M (L - X) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Fin.elim0, fun _ => p, ?_⟩
  exact ⟨h, rfl, fun _ => rfl, by simp [pathSign], by simp, fun j => j.elim0, fun j => j.elim0,
    fun t ht => (notMem_empty t ht).elim⟩

/-- The sum over the later gaps after a gap is added in front. -/
theorem sum_Ici_cons {r : ℕ} (a₀ : ℝ) (a : Fin r → ℝ) (j : Fin r) :
    ∑ i ∈ Finset.Ici j.succ, (Fin.cons a₀ a : Fin (r + 1) → ℝ) i = ∑ i ∈ Finset.Ici j, a i := by
  rw [← Fin.map_succEmb_Ici, Finset.sum_map]
  simp

/-- The sum over all gaps after a gap is added in front. -/
theorem sum_Ici_zero_cons {r : ℕ} (a₀ : ℝ) (a : Fin r → ℝ) :
    ∑ i ∈ Finset.Ici 0, (Fin.cons a₀ a : Fin (r + 1) → ℝ) i = a₀ + ∑ i, a i := by
  have h1 : Finset.Ici (0 : Fin (r + 1)) = Finset.univ := by
    ext i
    simp
  rw [h1, Fin.sum_univ_succ]
  simp

/-- A gap added in front of the others. The next point is the point `x₁` that the motion takes to
the ray. -/
theorem HasTail.cons {W₀ : WaveModel} {e₀ G : Point ≃ᵃⁱ[ℝ] Point} {g₀ : W₀.images.Element}
    {a₀ T : ℝ} (h : HasTail v P y M p L X μ τ ((imageMotion W₀.images e₀ g₀).trans G) (T + a₀))
    {x₀ x₁ : Point} (hx₀ : G x₀ = P T) (hx₁ : G (imageMotion W₀.images e₀ g₀ x₁) = P (T + a₀))
    (hW : W₀.ByImages) (ha : 0 < a₀) (hc₀ : e₀ ⁻¹' W₀.images.chamber ∈ 𝓝 x₀)
    (hc₁ : e₀ ⁻¹' W₀.images.chamber ∈ 𝓝 x₁) (hne : ∀ h, h ≠ g₀ →
      imageMotion W₀.images e₀ h x₁ ≠ imageMotion W₀.images e₀ g₀ x₁)
    (hs : imageSign W₀.images g₀ = 1) (hagree : AgreesNear v W₀ e₀ x₀ (a₀ + μ))
    (hy : x₀ = y (T + X)) : HasTail v P y M p L X μ (insert (T + X) τ) G T := by
  obtain ⟨r, W, e, g, a, x, h⟩ := h
  have h0 : x 0 = x₁ := by
    apply (imageMotion W₀.images e₀ g₀).injective
    apply G.injective
    exact h.unfolds.start.trans hx₁.symm
  subst h0
  have htime : L - ∑ i ∈ Finset.Ici 0, (Fin.cons a₀ a : Fin (r + 1) → ℝ) i = T + X := by
    rw [sum_Ici_zero_cons]
    linarith [h.total]
  refine ⟨r + 1, Fin.cons W₀ W, Fin.cons e₀ e,
    Fin.cons (α := fun j => ((Fin.cons W₀ W : Fin (r + 1) → WaveModel) j).images.Element) g₀ g,
      Fin.cons a₀ a, Fin.cons x₀ x, ⟨?_, h.last, h.turn, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hx₀, hW, ha, hc₀, hc₁, hne, h.unfolds⟩
  · rw [pathSign, Fin.prod_univ_succ]
    exact (congrArg₂ (· * ·) hs h.sign).trans (one_mul 1)
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    linarith [h.total]
  · exact fun j => Fin.cases hagree h.agree j
  · refine fun j => Fin.cases ?_ (fun j => ?_) j
    · rw [htime]
      exact hy
    · rw [sum_Ici_cons]
      exact h.places j
  · rintro t (rfl | ht)
    · exact ⟨0, htime⟩
    · obtain ⟨j, hj⟩ := h.times t ht
      exact ⟨j.succ, by rw [sum_Ici_cons, hj]⟩

/-- A free gap does not move the points. -/
theorem free_motion (G : Point ≃ᵃⁱ[ℝ] Point) :
    (imageMotion WaveModel.free.images (AffineIsometryEquiv.refl ℝ Point) ()).trans G = G := by
  ext z
  rfl

/-- A free gap added in front of the others. -/
theorem HasTail.free {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ T : ℝ}
    (h : HasTail v P y M p L X μ τ G (T + a₀)) {x₀ : Point} (hx₀ : G x₀ = P T) (ha : 0 < a₀)
    (hball : Metric.ball x₀ (a₀ + μ) ⊆ (tetrahedronInterior v : Set Point))
    (hy : x₀ = y (T + X)) : HasTail v P y M p L X μ (insert (T + X) τ) G T := by
  rw [← free_motion G] at h
  refine h.cons (x₁ := G.symm (P (T + a₀))) hx₀ ?_ trivial ha univ_mem univ_mem
    (fun g hg => (hg rfl).elim) ?_ ?_ hy
  · exact G.apply_symm_apply _
  · change (((1 : ℤˣ) : ℤ) : ℂ) = 1
    simp
  · rw [AgreesNear, inter_eq_right.mpr hball]
    exact (univ_inter _).symm

/-- Finitely many free gaps of the same length added in front of the others. -/
theorem HasTail.free_many {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ : ℝ} (ha : 0 < a₀) {x : ℝ → Point} :
    ∀ (n : ℕ) {T : ℝ}, HasTail v P y M p L X μ τ G (T + n * a₀) →
      (∀ m < n, G (x (T + m * a₀)) = P (T + m * a₀) ∧
        Metric.ball (x (T + m * a₀)) (a₀ + μ) ⊆ (tetrahedronInterior v : Set Point) ∧
          x (T + m * a₀) = y (T + m * a₀ + X)) →
        ∃ τ' : Set ℝ, HasTail v P y M p L X μ τ' G T ∧ τ ⊆ τ' ∧ ∀ m < n, T + m * a₀ + X ∈ τ'
  | 0, T, h, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨τ, h, subset_rfl, fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | n + 1, T, h, hx => by
    have hstep (m : ℕ) : T + a₀ + m * a₀ = T + (m + 1 : ℕ) * a₀ := by
      push_cast
      ring
    obtain ⟨τ', h1, h2, h3⟩ := HasTail.free_many ha (x := x) n (T := T + a₀)
      (by rwa [hstep]) (fun m hm => by
        rw [hstep]
        exact hx (m + 1) (by omega))
    have h4 := hx 0 (by omega)
    rw [Nat.cast_zero, zero_mul, add_zero] at h4
    refine ⟨_, h1.free h4.1 ha h4.2.1 h4.2.2, h2.trans (subset_insert _ _), fun m hm => ?_⟩
    cases m with
    | zero => exact Or.inl (by rw [Nat.cast_zero, zero_mul, add_zero])
    | succ m =>
      refine Or.inr ?_
      have h5 := h3 m (by omega)
      rwa [hstep] at h5

/-- The gap at the mirror edge added in front of the others. -/
theorem HasTail.mirror {e' : Point ≃ᵃⁱ[ℝ] Point} {a₀ T : ℝ}
    (h : HasTail v P y M p L X μ τ (halfTurn e') (T + a₀)) (ha : 0 < a₀)
    (h₁ : halfTurn e' (P T) = P (T + a₀)) (hc : e' (P T) ∈ wedgeSet (Real.pi / 2))
    (hagree : AgreesNear v (.image 1) e' (P T) (a₀ + μ)) (hy : P T = y (T + X)) :
    HasTail v P y M p L X μ (insert (T + X) τ) (AffineIsometryEquiv.refl ℝ Point) T := by
  have h2 : (WaveModel.image 1).images.chamber = wedgeSet (Real.pi / 2) := by
    change wedgeSet (Real.pi / ((1 + 1 : ℕ) : ℝ)) = _
    norm_num
  have hpi := Real.pi_pos
  have h3 : e' ⁻¹' (WaveModel.image 1).images.chamber ∈ 𝓝 (P T) := by
    rw [h2]
    exact ((LocalModel.isOpen_wedgeSet (by positivity) (by linarith)).preimage
      e'.continuous).mem_nhds hc
  have h4 : (imageMotion (WaveModel.image 1).images e' turnElement).trans
      (AffineIsometryEquiv.refl ℝ Point) = halfTurn e' := by
    ext z
    rfl
  rw [← h4] at h
  exact h.cons (x₀ := P T) (x₁ := P T) rfl h₁ trivial ha h3 h3
    (fun g hg => image_ne (by rw [h2]; exact hc) hg) sign_turnElement hagree hy

end HearingTetrahedra.Wave.RowEvaluation
