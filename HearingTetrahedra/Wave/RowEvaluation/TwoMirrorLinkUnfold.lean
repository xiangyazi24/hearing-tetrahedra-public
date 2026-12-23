import HearingTetrahedra.Wave.ImageEvaluation.DirectedOrbit
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorCover
import HearingTetrahedra.Wave.RowEvaluation.InteriorRay
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayChain
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorLinkGeometry

/-!
# The unfolding of a two-mirror ray

The ray starts shortly before the active edge, runs along the least triangle, is reflected once
in each mirror face and returns. Its gaps are free gaps along the sides and one gap at each
mirror corner. Every gap has a local model, and the path unfolds to a straight ray.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.FirstActive
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {i j k l : Face} {A B P Q : Point} {κ L : ℝ}

/-- The data of finitely many gaps that lead from the parameter `T` of the ray `R` to its
parameter `L - X`, with the sign `s` of the images. -/
structure SignedTail (v : Fin 4 → Point) (R y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point) (p : Point)
    (L X μ : ℝ) (τ : Set ℝ) (s : ℂ) (r : ℕ) (W : Fin r → WaveModel)
    (e : Fin r → Point ≃ᵃⁱ[ℝ] Point) (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ)
    (x : Fin (r + 1) → Point) (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop where
  /-- The gaps unfold to the ray. -/
  unfolds : UnfoldsTo R r W e g a x G T
  /-- The last point. -/
  last : x (Fin.last r) = p
  /-- The motion of the closed path. -/
  turn : ∀ z, motionFrom G r W e g (Fin.last r) z = M z
  /-- The product of the signs. -/
  sign : pathSign W g = s
  /-- The sum of the delays. -/
  total : T + ∑ j, a j = L - X
  /-- The delays are positive. -/
  pos : ∀ j, 0 < a j
  /-- The models are free or one mirror. -/
  kinds : ∀ j, W j = .free ∨ W j = .image 0
  /-- The local models. -/
  agree : ∀ j : Fin r, AgreesNear v (W j) (e j) (x j.castSucc) (a j + μ)
  /-- The points lie on the path. -/
  places : ∀ j : Fin r, x j.castSucc = y (L - ∑ i ∈ Finset.Ici j, a i)
  /-- The times at which gaps start. -/
  times : ∀ t ∈ τ, ∃ j : Fin r, L - ∑ i ∈ Finset.Ici j, a i = t

variable {R y : ℝ → Point} {M : Point ≃ᵃⁱ[ℝ] Point} {p : Point} {X μ : ℝ} {τ : Set ℝ} {s : ℂ}

/-- There are gaps from the parameter `T` with the motion `G` to the end. -/
def HasSignedTail (v : Fin 4 → Point) (R y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point) (p : Point)
    (L X μ : ℝ) (τ : Set ℝ) (s : ℂ) (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop :=
  ∃ (r : ℕ) (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (g : (j : Fin r) → (W j).images.Element) (a : Fin r → ℝ) (x : Fin (r + 1) → Point),
      SignedTail v R y M p L X μ τ s r W e g a x G T

/-- The end of the path. -/
theorem hasSignedTail_end (h : M p = R (L - X)) :
    HasSignedTail v R y M p L X μ ∅ 1 M (L - X) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Fin.elim0, fun _ => p, ?_⟩
  exact ⟨h, rfl, fun _ => rfl, by simp [pathSign], by simp, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun t ht => (notMem_empty t ht).elim⟩

/-- A gap added in front of the others. -/
theorem HasSignedTail.cons {W₀ : WaveModel} {e₀ G : Point ≃ᵃⁱ[ℝ] Point} {g₀ : W₀.images.Element}
    {a₀ T : ℝ}
    (h : HasSignedTail v R y M p L X μ τ s ((imageMotion W₀.images e₀ g₀).trans G) (T + a₀))
    {x₀ x₁ : Point} (hx₀ : G x₀ = R T) (hx₁ : G (imageMotion W₀.images e₀ g₀ x₁) = R (T + a₀))
    (hW : W₀.ByImages) (ha : 0 < a₀) (hc₀ : e₀ ⁻¹' W₀.images.chamber ∈ 𝓝 x₀)
    (hc₁ : e₀ ⁻¹' W₀.images.chamber ∈ 𝓝 x₁) (hne : ∀ h, h ≠ g₀ →
      imageMotion W₀.images e₀ h x₁ ≠ imageMotion W₀.images e₀ g₀ x₁)
    (hkind : W₀ = .free ∨ W₀ = .image 0) (hagree : AgreesNear v W₀ e₀ x₀ (a₀ + μ))
    (hy : x₀ = y (T + X)) :
    HasSignedTail v R y M p L X μ (insert (T + X) τ) (imageSign W₀.images g₀ * s) G T := by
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
      Fin.cons a₀ a, Fin.cons x₀ x, ⟨?_, h.last, h.turn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hx₀, hW, ha, hc₀, hc₁, hne, h.unfolds⟩
  · rw [pathSign, Fin.prod_univ_succ]
    exact congrArg₂ (· * ·) rfl h.sign
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    linarith [h.total]
  · exact fun j => Fin.cases ha h.pos j
  · exact fun j => Fin.cases hkind h.kinds j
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

/-- A free gap added in front of the others. -/
theorem HasSignedTail.free {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ T : ℝ}
    (h : HasSignedTail v R y M p L X μ τ s G (T + a₀)) {x₀ x₁ : Point} (hx₀ : G x₀ = R T)
    (hx₁ : G x₁ = R (T + a₀)) (ha : 0 < a₀)
    (hball : Metric.ball x₀ (a₀ + μ) ⊆ (tetrahedronInterior v : Set Point))
    (hy : x₀ = y (T + X)) :
    HasSignedTail v R y M p L X μ (insert (T + X) τ) s G T := by
  rw [← free_motion G] at h
  have key := h.cons (x₀ := x₀) (x₁ := x₁) hx₀ (by exact hx₁) trivial ha univ_mem univ_mem
    (fun g hg => (hg rfl).elim) (Or.inl rfl) (by
      rw [AgreesNear, inter_eq_right.mpr hball]
      exact (univ_inter _).symm) hy
  have h1 : imageSign WaveModel.free.images () = 1 := by
    change (((1 : ℤˣ) : ℤ) : ℂ) = 1
    simp
  rwa [h1, one_mul] at key

/-- Finitely many free gaps of the same length added in front of the others. -/
theorem HasSignedTail.free_many {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ : ℝ} (ha : 0 < a₀)
    {x : ℝ → Point} :
    ∀ (n : ℕ) {T : ℝ}, HasSignedTail v R y M p L X μ τ s G (T + n * a₀) →
      (∀ m ≤ n, G (x (T + m * a₀)) = R (T + m * a₀)) →
      (∀ m < n, Metric.ball (x (T + m * a₀)) (a₀ + μ) ⊆ (tetrahedronInterior v : Set Point) ∧
        x (T + m * a₀) = y (T + m * a₀ + X)) →
        ∃ τ' : Set ℝ, HasSignedTail v R y M p L X μ τ' s G T ∧ τ ⊆ τ' ∧ (0 < n → T + X ∈ τ')
  | 0, T, h, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨τ, h, subset_rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  | n + 1, T, h, hG, hx => by
    have hstep (m : ℕ) : T + a₀ + m * a₀ = T + (m + 1 : ℕ) * a₀ := by
      push_cast
      ring
    obtain ⟨τ', h1, h2, -⟩ := HasSignedTail.free_many ha (x := x) n
      (T := T + a₀) (by rwa [hstep]) (fun m hm => by
        rw [hstep]
        exact hG (m + 1) (by omega)) (fun m hm => by
        rw [hstep]
        exact hx (m + 1) (by omega))
    have h4 := hx 0 (by omega)
    have h5 := hG 0 (by omega)
    have h6 := hG 1 (by omega)
    rw [Nat.cast_zero, zero_mul, add_zero] at h4 h5
    rw [Nat.cast_one, one_mul] at h6
    exact ⟨_, h1.free h5 h6 ha h4.1 h4.2, h2.trans (subset_insert _ _), fun _ => Or.inl rfl⟩

/-- A free stretch of a side added in front of the others. -/
theorem HasSignedTail.stretch {G : Point ≃ᵃⁱ[ℝ] Point} {x : ℝ → Point} {T₁ T₂ ν : ℝ}
    (hT : T₁ < T₂) (hμ : 0 < μ) (hμν : 2 * μ ≤ ν)
    (h : HasSignedTail v R y M p L X μ τ s G T₂) (hG : ∀ T ∈ Icc T₁ T₂, G (x T) = R T)
    (hx : ∀ T ∈ Icc T₁ T₂, Metric.ball (x T) ν ⊆ (tetrahedronInterior v : Set Point) ∧
      x T = y (T + X)) :
    ∃ τ' : Set ℝ, HasSignedTail v R y M p L X μ τ' s G T₁ ∧ τ ⊆ τ' ∧ T₁ + X ∈ τ' := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T₂ - T₁) / μ)
  have hn0 : 0 < (n : ℝ) := (div_pos (sub_pos.mpr hT) hμ).trans hn
  set a₀ := (T₂ - T₁) / n with ha₀
  have ha : 0 < a₀ := div_pos (sub_pos.mpr hT) hn0
  have haμ : a₀ ≤ μ := by
    rw [ha₀, div_le_iff₀ hn0, mul_comm]
    exact ((div_lt_iff₀ hμ).mp hn).le
  have hend : T₁ + n * a₀ = T₂ := by
    rw [ha₀, mul_div_cancel₀ _ hn0.ne']
    ring
  have mem (m : ℕ) (hm : m ≤ n) : T₁ + m * a₀ ∈ Icc T₁ T₂ := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) ha.le), ?_⟩
    rw [← hend]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) ha.le) _
  obtain ⟨τ', h1, h2, h3⟩ := HasSignedTail.free_many ha (x := x) n (T := T₁)
    (by rwa [hend]) (fun m hm => hG _ (mem m hm)) (fun m hm => by
      have h4 := hx _ (mem m hm.le)
      refine ⟨(Metric.ball_subset_ball ?_).trans h4.1, h4.2⟩
      linarith)
  exact ⟨τ', h1, h2, h3 (Nat.cast_pos.mp hn0)⟩

/-- The gap at a mirror corner added in front of the others. -/
theorem HasSignedTail.mirror (hv : AffineIndependent ℝ v) {m n : Face} {em : Point ≃ᵃⁱ[ℝ] Point}
    {K : Point} (hem : EdgePlacement v m n K em) (hKm : FourFacePaths.bary v m K = 0)
    {G G' : Point ≃ᵃⁱ[ℝ] Point} (hG' : ∀ z, G' z = G (faceMirror v m z)) {a₀ T : ℝ}
    (h : HasSignedTail v R y M p L X μ τ s G' (T + a₀)) {x₀ x₁ : Point} (hx₀ : G x₀ = R T)
    (hx₁ : G' x₁ = R (T + a₀)) (ha : 0 < a₀) (hm₀ : 0 < FourFacePaths.bary v m x₀)
    (hm₁ : 0 < FourFacePaths.bary v m x₁)
    (hball : ∀ z ∈ Metric.ball x₀ (a₀ + μ), ∀ f, f ≠ m → 0 < FourFacePaths.bary v f z)
    (hy : x₀ = y (T + X)) :
    HasSignedTail v R y M p L X μ (insert (T + X) τ) (-s) G T := by
  obtain ⟨coord, mir⟩ := placement_mirror (k := 1) hv hem.grad_i hem.foot hKm
  have gpos : 0 < ‖grad v m‖ := hem.pos_i
  have pos (z : Point) : 0 < FourFacePaths.bary v m z ↔ 0 < em z 1 := by
    rw [coord, mul_pos_iff_of_pos_left gpos]
  have motion : (imageMotion (WaveModel.image 0).images em mirrorElement).trans G = G' := by
    ext1 z
    rw [hG']
    change G (imageMotion (WaveModel.image 0).images em mirrorElement z) = G (faceMirror v m z)
    congr 1
    apply em.injective
    rw [apply_imageMotion, action_mirrorElement, mir]
  have agree : AgreesNear v (.image 0) em x₀ (a₀ + μ) := by
    refine Set.ext fun z => and_congr_left fun hz => ?_
    change z ∈ (tetrahedronInterior v : Set Point) ↔ em z ∈ (WaveModel.image 0).images.chamber
    rw [mem_chamber_half, ← pos, SetLike.mem_coe,
      ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    refine ⟨fun h => h m, fun h f => ?_⟩
    rcases eq_or_ne f m with rfl | hf
    · exact h
    · exact hball z hz f hf
  have chamber (z : Point) (hz : 0 < FourFacePaths.bary v m z) :
      em ⁻¹' (WaveModel.image 0).images.chamber ∈ 𝓝 z := by
    have h1 : em ⁻¹' (WaveModel.image 0).images.chamber = {z | 0 < em z 1} :=
      Set.ext fun z => mem_chamber_half (em z)
    rw [h1]
    exact (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 1).comp em.continuous)).mem_nhds ((pos z).mp hz)
  have ne : ∀ h, h ≠ mirrorElement → imageMotion (WaveModel.image 0).images em h x₁ ≠
      imageMotion (WaveModel.image 0).images em mirrorElement x₁ := by
    intro h hh heq
    have h1 := congrArg em heq
    rw [apply_imageMotion, apply_imageMotion, action_of_ne_mirrorElement hh,
      action_mirrorElement] at h1
    have h2 := congrArg (fun q : Point => q 1) h1
    simp only [negCoord_apply, if_true] at h2
    linarith [(pos x₁).mp hm₁]
  have key := HasSignedTail.cons (W₀ := .image 0) (e₀ := em) (G := G) (g₀ := mirrorElement)
    (motion.symm ▸ h) (x₀ := x₀) (x₁ := x₁) hx₀ (by
      rw [← hx₁, ← motion]
      rfl) trivial ha (chamber x₀ hm₀) (chamber x₁ hm₁) ne (Or.inr rfl) agree hy
  rwa [sign_mirrorElement, neg_one_mul] at key

/-- The affine action of a mirror. -/
theorem faceMirror_add (m : Face) (z w : Point) :
    faceMirror v m (z + w) = faceMirror v m z + faceTurn v m w := by
  have h := (faceMirror v m).map_vadd z w
  rw [vadd_eq_add, vadd_eq_add, faceMirror_linear] at h
  rw [add_comm z w, h, add_comm]

/-- A mirror is an involution. -/
theorem faceMirror_faceMirror (hv : AffineIndependent ℝ v) (m : Face) (z : Point) :
    faceMirror v m (faceMirror v m z) = z := by
  rw [faceMirror_apply, faceMirror_apply]
  conv_lhs => rw [reflectFace]
  rw [bary_reflectFace_self hv, reflectFace, mul_neg, neg_div, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

/-- A barycentric coordinate along a segment. -/
theorem bary_along (m : Face) (a b : Point) (c : ℝ) :
    FourFacePaths.bary v m (a + c • (b - a)) =
      (1 - c) * FourFacePaths.bary v m a + c * FourFacePaths.bary v m b := by
  have h1 := bary_sub v m (a + c • (b - a)) a
  have h2 := bary_sub v m b a
  rw [add_sub_cancel_left, real_inner_smul_right] at h1
  linear_combination h1 - c * h2

/-- The two directions of the sides at the active edge are different. -/
theorem mirrorSides_ne (T : MirrorTriangle v i j k l A B P Q κ L) :
    mirrorSideOut v k l A L ≠ mirrorSideOut v l k A L := by
  intro h
  have hv := T.independent
  have hL := T.pos
  obtain ⟨s, t, hs, hst, ht, hP, hQ⟩ := T.on_chord T.P_k T.Q_l T.perimeter.le
  have hPm : faceMirror v k P = P := by rw [faceMirror_apply, reflectFace_of_mem T.P_k]
  have hQm : faceMirror v l Q = Q := by rw [faceMirror_apply, reflectFace_of_mem T.Q_l]
  have hC : faceMirror v l A = faceMirror v k A + unfoldedChord v k l A := by
    rw [faceMirror_apply, faceMirror_apply, unfoldedChord, add_sub_cancel]
  rw [← faceMirror_apply] at hP hQ
  have eP : P = A + (s * L) • mirrorSideOut v k l A L := by
    conv_lhs => rw [← hPm, hP, faceMirror_add, faceMirror_faceMirror hv, map_smul]
    rw [mirrorSideOut, smul_smul, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  have eQ : Q = A + ((1 - t) * L) • mirrorSideOut v l k A L := by
    have h1 : Q = faceMirror v l A + (t - 1) • unfoldedChord v k l A := by
      rw [hC, hQ]
      module
    have h2 : unfoldedChord v l k A = -unfoldedChord v k l A := by
      rw [unfoldedChord, unfoldedChord, neg_sub]
    conv_lhs => rw [← hQm, h1, faceMirror_add, faceMirror_faceMirror hv, map_smul]
    rw [mirrorSideOut, h2, map_neg, smul_neg, smul_neg, smul_smul, mul_assoc,
      mul_inv_cancel₀ hL.ne', mul_one, ← neg_smul, neg_sub]
  rw [← h] at eQ
  have oc := T.open_contacts
  have line (m : Face) (c : ℝ) : FourFacePaths.bary v m (A + c • mirrorSideOut v k l A L) =
      FourFacePaths.bary v m A + c * ⟪grad v m, mirrorSideOut v k l A L⟫ := by
    have h1 := bary_sub v m (A + c • mirrorSideOut v k l A L) A
    rw [add_sub_cancel_left, real_inner_smul_right] at h1
    linarith
  have k1 := line k (s * L)
  have k2 := line k ((1 - t) * L)
  have l1 := line l (s * L)
  have l2 := line l ((1 - t) * L)
  rw [← eP] at k1 l1
  rw [← eQ] at k2 l2
  rw [T.P_k] at k1
  rw [T.Q_l] at l2
  have a1 := T.A_k
  have a2 := T.A_l
  have b1 := oc.2.2.2
  have b2 := oc.1.2.2
  have h1 : (1 - t) * L < s * L := by
    by_contra hc
    have h2 := not_lt.mp hc
    have h3 : ⟪grad v k, mirrorSideOut v k l A L⟫ ≤ 0 := by
      have h4 : 0 ≤ s * L := mul_nonneg hs hL.le
      by_contra h5
      have := mul_nonneg h4 (not_le.mp h5).le
      linarith
    have := mul_le_mul_of_nonpos_right h2 h3
    linarith
  have h2 : s * L < (1 - t) * L := by
    by_contra hc
    have h2 := not_lt.mp hc
    have h3 : ⟪grad v l, mirrorSideOut v k l A L⟫ ≤ 0 := by
      have h4 : 0 ≤ (1 - t) * L := mul_nonneg (sub_nonneg.mpr ht) hL.le
      by_contra h5
      have := mul_nonneg h4 (not_le.mp h5).le
      linarith
    have := mul_le_mul_of_nonpos_right h2 h3
    linarith
  exact lt_asymm h1 h2

/-- **The unfolding of a two-mirror ray.** For every small distance `x` of the start before the
active edge the closed ray through the corners of the least triangle has gaps with local models
that unfold to the straight ray leaving the edge, and a directed orbit along it. -/
theorem exists_mirror_unfolding (T : MirrorTriangle v i j k l A B P Q κ L)
    {e : Point ≃ᵃⁱ[ℝ] Point} (he : EdgePlacement v i j A e) {y : Path} (hy : y ∈ rays v L)
    (hvis : OrderedVisits y L (A, P, Q)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      ∃ (r : ℕ) (model : Fin (r + 1) → WaveModel) (place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point)
        (image : (j : Fin (r + 1)) → (model j).images.Element) (delay : Fin (r + 1) → ℝ)
        (center : Fin (r + 2) → Point) (O : DirectedOrbit v L),
        UnfoldsTo (fun t => A + t • mirrorSideOut v k l A L) (r + 1) model place image delay
            center (AffineIsometryEquiv.refl ℝ Point) x ∧
          center 0 = A + x • mirrorSideOut v k l A L ∧
          center (Fin.last (r + 1)) = A - x • mirrorSideIn v k l A L ∧
          (∀ z, pathMotion (r + 1) model place image z = mirrorMotion v k l z) ∧
          pathSign model image = 1 ∧ (∀ m, 0 < delay m) ∧
          (∀ m, model m = .free ∨ model m = .image 0) ∧ x + x + ∑ m, delay m = L ∧
          O.path 0 = A - x • mirrorSideIn v k l A L ∧ O.dir = mirrorSideIn v k l A L ∧
          (∀ m : Fin (r + 1), center m.castSucc = O.path (lateTime L delay m)) ∧
          (∃ c, O.path = timeShift y c) ∧ O.path x = A ∧
          O.path (x + x) = A + x • mirrorSideOut v k l A L ∧
          (∀ u, O.path u = A → ∃ n : ℤ, u = x + n * L) ∧
          HasLinkModels v (Fin.cons (A - x • mirrorSideIn v k l A L) center)
            (linkDelay (x + x) delay) (linkModels (.wedge (dihedral v i j)) model)
            (linkPlaces e place) ∧
          ∀ z ∈ rays v L, z 0 = O.path 0 →
            (∀ m : Fin (r + 1), z (lateTime L delay m) = O.path (lateTime L delay m)) →
              z = O.path := by
  have hv := T.independent
  have hL := T.pos
  obtain ⟨s, t, hs0, hst, ht1, hP, hQ⟩ := T.on_chord T.P_k T.Q_l T.perimeter.le
  have oc := T.open_contacts
  obtain ⟨C, hC⟩ : ∃ z, z = unfoldedChord v k l A := ⟨_, rfl⟩
  obtain ⟨uo, huo⟩ : ∃ z, z = mirrorSideOut v k l A L := ⟨_, rfl⟩
  obtain ⟨ui, hui⟩ : ∃ z, z = mirrorSideIn v k l A L := ⟨_, rfl⟩
  have hCn : ‖C‖ = L := by rw [hC, unfoldedChord, ← dist_eq_norm, dist_comm, T.size]
  have huon : ‖uo‖ = 1 := by
    rw [huo, mirrorSideOut, norm_smul, LinearIsometryEquiv.norm_map, ← hC, hCn, norm_inv,
      Real.norm_of_nonneg hL.le, inv_mul_cancel₀ hL.ne']
  have huin : ‖ui‖ = 1 := by
    rw [hui, mirrorSideIn, norm_smul, LinearIsometryEquiv.norm_map, ← hC, hCn, norm_inv,
      Real.norm_of_nonneg hL.le, inv_mul_cancel₀ hL.ne']
  have hlC : faceMirror v l A = faceMirror v k A + C := by
    rw [hC, faceMirror_apply, faceMirror_apply, unfoldedChord, add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ f : ℝ → Point, f = fun r => faceMirror v k A + (r / L) • C := ⟨_, rfl⟩
  have hturnk : faceTurn v k C = L • uo := by
    rw [huo, mirrorSideOut, ← hC, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hturnl : faceTurn v l C = L • ui := by
    rw [hui, mirrorSideIn, ← hC, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have kW (r : ℝ) : faceMirror v k (W r) = A + r • uo := by
    rw [hW]
    change faceMirror v k (faceMirror v k A + (r / L) • C) = _
    rw [faceMirror_add, faceMirror_faceMirror hv, map_smul, hturnk, smul_smul,
      div_mul_cancel₀ _ hL.ne']
  have lW (r : ℝ) : faceMirror v l (W r) = A + (r - L) • ui := by
    have h1 : W r = faceMirror v l A + (r / L - 1) • C := by
      rw [hW, hlC]
      module
    rw [h1, faceMirror_add, faceMirror_faceMirror hv, map_smul, hturnl, smul_smul, sub_mul,
      one_mul, div_mul_cancel₀ _ hL.ne']
  have hPW : P = W (s * L) := by
    rw [hP, hW, hC, faceMirror_apply]
    change _ = _ + (s * L / L) • _
    rw [mul_div_cancel_right₀ _ hL.ne']
  have hQW : Q = W (t * L) := by
    rw [hQ, hW, hC, faceMirror_apply]
    change _ = _ + (t * L / L) • _
    rw [mul_div_cancel_right₀ _ hL.ne']
  have hPu : P = A + (s * L) • uo := by
    rw [← kW, ← hPW, faceMirror_apply, reflectFace_of_mem T.P_k]
  have hQu : Q = A + (t * L - L) • ui := by
    rw [← lW, ← hQW, faceMirror_apply, reflectFace_of_mem T.Q_l]
  have hs : 0 < s := by
    refine lt_of_le_of_ne hs0 fun h => ?_
    have h1 : P = A := by rw [hPu, ← h, zero_mul, zero_smul, add_zero]
    have h2 := T.A_k
    rw [← h1, T.P_k] at h2
    exact lt_irrefl _ h2
  have ht : t < 1 := by
    refine lt_of_le_of_ne ht1 fun h => ?_
    have h1 : Q = A := by rw [hQu, h, one_mul, sub_self, zero_smul, add_zero]
    have h2 := T.A_l
    rw [← h1, T.Q_l] at h2
    exact lt_irrefl _ h2
  have hstlt : s < t := by
    refine lt_of_le_of_ne hst fun h => T.corners_ne ?_
    rw [hPW, hQW, h]
  have hsL : 0 < s * L := mul_pos hs hL
  have hstL : s * L < t * L := mul_lt_mul_of_pos_right hstlt hL
  have htL : t * L < L := mul_lt_of_lt_one_left hL ht
  have dAP : dist A P = s * L := by
    rw [dist_comm, dist_eq_norm, hPu, add_sub_cancel_left, norm_smul, huon, mul_one,
      Real.norm_of_nonneg hsL.le]
  have dPQ : dist P Q = t * L - s * L := by
    have h1 : Q - P = ((t * L - s * L) / L) • C := by
      rw [hPW, hQW, hW, sub_div]
      module
    rw [dist_comm, dist_eq_norm, h1, norm_smul, hCn,
      Real.norm_of_nonneg (div_nonneg (by linarith) hL.le), div_mul_cancel₀ _ hL.ne']
  have dQA : dist Q A = L - t * L := by
    rw [dist_eq_norm, hQu, add_sub_cancel_left, norm_smul, huin, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), neg_sub]
  -- the path with the active edge at the time zero
  obtain ⟨t₀, t₁, t₂, h01, h12, h20, h0, h1, h2⟩ := hvis
  change y t₀ = A at h0
  change y t₁ = P at h1
  change y t₂ = Q at h2
  obtain ⟨Y, hY⟩ : ∃ z, z = timeShift y t₀ := ⟨_, rfl⟩
  have hYr : Y ∈ rays v L := hY ▸ periodicRay_shiftPath hy t₀
  have hper : Function.Periodic Y L := PeriodicRay.periodic hYr
  have hlip := lipschitz_of_periodicRay hYr
  have htimes : t₁ - t₀ = s * L ∧ t₂ - t₀ = t * L := by
    have hlipy := lipschitz_of_periodicRay hy
    have b1 := dist_le_of_lipschitz hlipy t₀ t₁
    have b2 := dist_le_of_lipschitz hlipy t₁ t₂
    have b3 := dist_le_of_lipschitz hlipy t₂ (t₀ + L)
    rw [h0, h1, abs_of_nonpos (by linarith), dAP] at b1
    rw [h1, h2, abs_of_nonpos (by linarith), dPQ] at b2
    rw [PeriodicRay.periodic hy t₀, h0, h2, abs_of_nonpos (by linarith), dQA] at b3
    constructor <;> linarith
  have Y0 : Y 0 = A := by rw [hY, timeShift_apply, zero_add, h0]
  have YP : Y (s * L) = P := by
    rw [hY, timeShift_apply, show s * L + t₀ = t₁ by linarith [htimes.1], h1]
  have YQ : Y (t * L) = Q := by
    rw [hY, timeShift_apply, show t * L + t₀ = t₂ by linarith [htimes.2], h2]
  have YL : Y L = A := by
    have h3 := hper 0
    rw [zero_add, Y0] at h3
    exact h3
  have arc1 : ∀ r ∈ Icc 0 (s * L), Y r = A + r • uo := by
    intro r hr
    have h3 := line_of_lipschitz hlip huon Y0 (b := s * L) (by rw [YP, sub_zero, ← hPu]) r hr
    rwa [sub_zero] at h3
  have hd2 : ‖L⁻¹ • C‖ = 1 := by
    rw [norm_smul, hCn, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_cancel₀ hL.ne']
  have arc2 : ∀ r ∈ Icc (s * L) (t * L), Y r = W r := by
    intro r hr
    have step (c : ℝ) : P + (c - s * L) • (L⁻¹ • C) = W c := by
      rw [hPW, hW]
      change _ + _ = faceMirror v k A + (c / L) • C
      rw [sub_smul, smul_smul, smul_smul, ← div_eq_mul_inv, ← div_eq_mul_inv]
      module
    have h3 := line_of_lipschitz hlip hd2 YP (b := t * L) (by rw [YQ, step, ← hQW]) r hr
    rw [h3, step]
  have arc3 : ∀ r ∈ Icc (t * L) L, Y r = A + (r - L) • ui := by
    intro r hr
    have step (c : ℝ) : Q + (c - t * L) • ui = A + (c - L) • ui := by
      rw [hQu]
      module
    have h3 := line_of_lipschitz hlip huin YQ (b := L) (by
      rw [YL, step, sub_self, zero_smul, add_zero]) r hr
    rw [h3, step]
  have arc0 : ∀ r ∈ Icc (t * L - L) 0, Y r = A + r • ui := by
    intro r hr
    rw [← hper r, arc3 (r + L) ⟨by linarith [hr.1], by linarith [hr.2]⟩, add_sub_cancel_right]
  -- the points of the sides
  have mem (z : Point) : z ∈ (tetrahedronInterior v : Set Point) ↔ ∀ m, 0 < FourFacePaths.bary v m z :=
    ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv z
  have pos (c a b : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a ∨ 0 < b) :
      0 < (1 - c) * a + c * b := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hc1) h) (mul_nonneg hc0.le hb)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hc1).le ha) (mul_pos hc0 h)
  have nonneg_P (m : Face) : 0 ≤ FourFacePaths.bary v m P := T.P_in m
  have nonneg_Q (m : Face) : 0 ≤ FourFacePaths.bary v m Q := T.Q_in m
  have nonneg_A (m : Face) : 0 ≤ FourFacePaths.bary v m A := by
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [T.A_i.ge, T.A_j.ge, T.A_k.le, T.A_l.le]
  have int1 : ∀ r, 0 < r → r < s * L → Y r ∈ (tetrahedronInterior v : Set Point) := by
    intro r hr0 hr1
    have h3 : Y r = A + (r / (s * L)) • (P - A) := by
      rw [arc1 r ⟨hr0.le, hr1.le⟩, hPu, add_sub_cancel_left, smul_smul,
        div_mul_cancel₀ _ hsL.ne']
    refine (mem _).mpr fun m => ?_
    rw [h3, bary_along]
    refine pos _ _ _ (div_pos hr0 hsL) ((div_lt_one hsL).mpr hr1) (nonneg_A m) (nonneg_P m) ?_
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [Or.inr oc.1.1, Or.inr oc.1.2.1, Or.inl T.A_k, Or.inl T.A_l]
  have mid (r : ℝ) : W r = P + ((r - s * L) / (t * L - s * L)) • (Q - P) := by
    have hd : t * L - s * L ≠ 0 := by linarith
    have h3 : Q - P = ((t * L - s * L) / L) • C := by
      rw [hPW, hQW, hW, sub_div]
      module
    have h4 : (r - s * L) / (t * L - s * L) * ((t * L - s * L) / L) = r / L - s * L / L := by
      rw [div_mul_div_cancel₀ hd, sub_div]
    rw [h3, smul_smul, h4, hPW, hW]
    module
  have int2 : ∀ r, s * L < r → r < t * L → Y r ∈ (tetrahedronInterior v : Set Point) := by
    intro r hr0 hr1
    have hd : 0 < t * L - s * L := by linarith
    refine (mem _).mpr fun m => ?_
    rw [arc2 r ⟨hr0.le, hr1.le⟩, mid, bary_along]
    refine pos _ _ _ (div_pos (by linarith) hd) ((div_lt_one hd).mpr (by linarith))
      (nonneg_P m) (nonneg_Q m) ?_
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [Or.inl oc.1.1, Or.inl oc.1.2.1, Or.inr oc.2.2.2, Or.inl oc.1.2.2]
  have int3 : ∀ r, t * L < r → r < L → Y r ∈ (tetrahedronInterior v : Set Point) := by
    intro r hr0 hr1
    have hd : 0 < L - t * L := by linarith
    have h3 : Y r = Q + ((r - t * L) / (L - t * L)) • (A - Q) := by
      have h4 : A - Q = (L - t * L) • ui := by
        rw [hQu]
        module
      rw [arc3 r ⟨hr0.le, hr1.le⟩, h4, smul_smul, div_mul_cancel₀ _ hd.ne', hQu]
      module
    refine (mem _).mpr fun m => ?_
    rw [h3, bary_along]
    refine pos _ _ _ (div_pos (by linarith) hd) ((div_lt_one hd).mpr (by linarith))
      (nonneg_Q m) (nonneg_A m) ?_
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [Or.inl oc.2.1, Or.inl oc.2.2.1, Or.inl oc.2.2.2, Or.inr T.A_l]
  have only : ∀ u, Y u = A → ∃ n : ℤ, u = n * L := by
    intro u hu
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hL u 0
    rw [zero_add] at hn
    obtain ⟨r, hrn⟩ : ∃ z, z = u + n • L := ⟨_, rfl⟩
    have hr : r ∈ Ico 0 L := hrn ▸ hn
    have hrA : Y r = A := by rw [hrn, hper.zsmul n u, hu]
    have hr0 : r = 0 := by
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
      have zero (c : ℝ) (w : Point) (hw : ‖w‖ = 1) (h : A + c • w = A) : c = 0 := by
        rw [add_eq_left] at h
        exact (smul_eq_zero.mp h).resolve_right fun h0 => by simp [h0] at hw
      rcases le_or_gt r (s * L) with h4 | h4
      · rw [arc1 r ⟨hr.1, h4⟩] at hrA
        exact hne (zero r uo huon hrA)
      rcases le_or_gt r (t * L) with h5 | h5
      · have hd : 0 < t * L - s * L := by linarith
        have h6 : 0 < FourFacePaths.bary v i (W r) := by
          rw [mid, bary_along]
          have h7 : (r - s * L) / (t * L - s * L) ≤ 1 := (div_le_one hd).mpr (by linarith)
          have h8 : 0 ≤ (r - s * L) / (t * L - s * L) := div_nonneg (by linarith) hd.le
          rcases h7.lt_or_eq with h7 | h7
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h7) oc.1.1)
              (mul_nonneg h8 oc.2.1.le)
          · rw [h7, sub_self, zero_mul, zero_add, one_mul]
            exact oc.2.1
        rw [← arc2 r ⟨h4.le, h5⟩, hrA, T.A_i] at h6
        exact lt_irrefl _ h6
      · rw [arc3 r ⟨h5.le, hr.2.le⟩] at hrA
        linarith [zero (r - L) ui huin hrA, hr.2]
    refine ⟨-n, ?_⟩
    rw [hr0, zsmul_eq_mul] at hrn
    push_cast
    linarith
  -- radii
  have ball3 (K : Point) (S : Set Face) (h : ∀ m ∈ S, 0 < FourFacePaths.bary v m K) :
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball K ρ, ∀ m ∈ S, 0 < FourFacePaths.bary v m z := by
    have h1 : IsOpen {z : Point | ∀ m ∈ S, 0 < FourFacePaths.bary v m z} := by
      have h2 : {z : Point | ∀ m ∈ S, 0 < FourFacePaths.bary v m z} =
          ⋂ m ∈ S, {z | 0 < FourFacePaths.bary v m z} := by
        ext z
        simp
      rw [h2]
      exact S.toFinite.isOpen_biInter fun m _ => isOpen_lt continuous_const (continuous_bary m)
    exact Metric.isOpen_iff.mp h1 K h
  obtain ⟨ρP, hρP, bP⟩ := ball3 P {m | m ≠ k} fun m hm => by
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [oc.1.1, oc.1.2.1, (hm rfl).elim, oc.1.2.2]
  obtain ⟨ρQ, hρQ, bQ⟩ := ball3 Q {m | m ≠ l} fun m hm => by
    rcases T.cover m with rfl | rfl | rfl | rfl
    exacts [oc.2.1, oc.2.2.1, oc.2.2.2, (hm rfl).elim]
  obtain ⟨ρA, hρA, bA⟩ := exists_ball_bary v T.A_k T.A_l
  obtain ⟨e1, he1⟩ := exists_edgePlacement hv T.ne_kl T.B_k T.B_l
  obtain ⟨e2, he2⟩ := exists_edgePlacement hv T.ne_kl.symm T.B_l T.B_k
  have small : ∃ x₀ : ℝ, 0 < x₀ ∧ 8 * x₀ ≤ ρP ∧ 8 * x₀ ≤ ρQ ∧ 8 * x₀ ≤ ρA ∧ 8 * x₀ ≤ s * L ∧
      8 * x₀ ≤ t * L - s * L ∧ 8 * x₀ ≤ L - t * L := by
    refine ⟨min ρP (min ρQ (min ρA (min (s * L) (min (t * L - s * L) (L - t * L))))) / 8, ?_, ?_⟩
    · refine div_pos ?_ (by norm_num)
      simp only [lt_min_iff]
      exact ⟨hρP, hρQ, hρA, hsL, by linarith, by linarith⟩
    · rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
      simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨x₀, hx₀, q1, q2, q3, q4, q5, q6⟩ := small
  refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
  -- balls along the sides
  have arcball (a b : ℝ) (h : ∀ r ∈ Icc a b, Y r ∈ (tetrahedronInterior v : Set Point)) :
      ∃ ν : ℝ, 0 < ν ∧ ∀ r ∈ Icc a b, Metric.ball (Y r) ν ⊆
        (tetrahedronInterior v : Set Point) :=
    exists_ball_subset (tetrahedronInterior v).isOpen Y.continuous h
  obtain ⟨ν1, hν1, n1⟩ := arcball x (s * L - x) fun r hr =>
    int1 r (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨ν2, hν2, n2⟩ := arcball (s * L + x) (t * L - x) fun r hr =>
    int2 r (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨ν3, hν3, n3⟩ := arcball (t * L + x) (L - x) fun r hr =>
    int3 r (by linarith [hr.1]) (by linarith [hr.2])
  obtain ⟨μ, hμ, μx, μ1, μ2, μ3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ x ∧ 2 * μ ≤ ν1 ∧ 2 * μ ≤ ν2 ∧
      2 * μ ≤ ν3 := by
    refine ⟨min x (min ν1 (min ν2 ν3) / 2), lt_min hx (div_pos (lt_min hν1 (lt_min hν2 hν3))
      two_pos), min_le_left _ _, ?_⟩
    have h3 : 2 * min x (min ν1 (min ν2 ν3) / 2) ≤ min ν1 (min ν2 ν3) := by
      linarith [min_le_right x (min ν1 (min ν2 ν3) / 2)]
    exact ⟨h3.trans (min_le_left _ _),
      h3.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h3.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨M, hM⟩ : ∃ z, z = mirrorMotion v k l := ⟨_, rfl⟩
  have hMz (z : Point) : M z = faceMirror v k (faceMirror v l z) := by
    rw [hM]
    rfl
  have G3 (r : ℝ) (hr : r ∈ Icc (t * L) L) : M (Y r) = A + r • uo := by
    rw [hMz, arc3 r hr, ← lW, faceMirror_faceMirror hv, kW]
  have G2 (r : ℝ) (hr : r ∈ Icc (s * L) (t * L)) : faceMirror v k (Y r) = A + r • uo := by
    rw [arc2 r hr, kW]
  obtain ⟨Z, hZ⟩ : ∃ z, z = timeShift Y (-x) := ⟨_, rfl⟩
  have hZY (r : ℝ) : Z (r + x) = Y r := by
    rw [hZ, timeShift_apply, add_neg_cancel_right]
  have hYx : Y (-x) = A - x • ui := by
    rw [arc0 (-x) ⟨by linarith, by linarith⟩, neg_smul, sub_eq_add_neg]
  have hYLx : Y (L - x) = A - x • ui := by
    rw [sub_eq_neg_add, hper (-x), hYx]
  let R : ℝ → Point := fun r => A + r • uo
  let end_ : Point := A - x • ui
  have tail0 : HasSignedTail v R (⇑Z) M end_ L x μ ∅ 1 M (L - x) := by
    refine hasSignedTail_end ?_
    change M (A - x • ui) = A + (L - x) • uo
    rw [← hYLx, G3 _ ⟨by linarith, by linarith⟩]
  obtain ⟨τ1, tail1, -, m5⟩ := HasSignedTail.stretch (v := v) (x := ⇑Y) (T₁ := t * L + x)
    (ν := ν3) (by linarith) hμ μ3 tail0 (fun r hr => G3 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr => ⟨n3 r hr, (hZY r).symm⟩)
  obtain ⟨G1, hG1⟩ : ∃ z, z = faceMirror v k := ⟨_, rfl⟩
  have tail2 := HasSignedTail.mirror (T := t * L - x) (a₀ := x + x) (G := G1) (G' := M) (R := R) hv he2
    T.B_l (fun z => by rw [hG1, hMz]) (by
      rwa [show t * L - x + (x + x) = t * L + x by ring]) (x₀ := Y (t * L - x))
    (x₁ := Y (t * L + x)) (by
      rw [hG1]
      exact G2 _ ⟨by linarith, by linarith⟩) (by
      rw [show t * L - x + (x + x) = t * L + x by ring]
      exact G3 _ ⟨by linarith, by linarith⟩) (by linarith)
    ((mem _).mp (int2 _ (by linarith) (by linarith)) l)
    ((mem _).mp (int3 _ (by linarith) (by linarith)) l) (fun z hz f hf => by
      refine bQ z ?_ f hf
      have h3 : dist (Y (t * L - x)) Q ≤ x := by
        rw [← YQ]
        exact (dist_le_of_lipschitz hlip _ _).trans_eq (by
          rw [show t * L - x - t * L = -x by ring, abs_neg, abs_of_pos hx])
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (Y (t * L - x)) Q]) (hZY _).symm
  obtain ⟨τ3, tail3, s3, m3⟩ := HasSignedTail.stretch (v := v) (x := ⇑Y) (T₁ := s * L + x)
    (ν := ν2) (by linarith) hμ μ2 tail2 (fun r hr => by
      rw [hG1]
      exact G2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩) (fun r hr => ⟨n2 r hr, (hZY r).symm⟩)
  have tail4 := HasSignedTail.mirror (T := s * L - x) (a₀ := x + x)
    (G := AffineIsometryEquiv.refl ℝ Point) (G' := G1) (R := R) hv he1 T.B_k (fun z => by rw [hG1]; rfl) (by
      rwa [show s * L - x + (x + x) = s * L + x by ring]) (x₀ := Y (s * L - x))
    (x₁ := Y (s * L + x)) (arc1 (s * L - x) ⟨by linarith, by linarith⟩) (by
      rw [show s * L - x + (x + x) = s * L + x by ring, hG1]
      exact G2 _ ⟨by linarith, by linarith⟩) (by linarith)
    ((mem _).mp (int1 _ (by linarith) (by linarith)) k)
    ((mem _).mp (int2 _ (by linarith) (by linarith)) k) (fun z hz f hf => by
      refine bP z ?_ f hf
      have h3 : dist (Y (s * L - x)) P ≤ x := by
        rw [← YP]
        exact (dist_le_of_lipschitz hlip _ _).trans_eq (by
          rw [show s * L - x - s * L = -x by ring, abs_neg, abs_of_pos hx])
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z (Y (s * L - x)) P]) (hZY _).symm
  rw [neg_neg] at tail4
  obtain ⟨τ5, tail5, s5, m1⟩ := HasSignedTail.stretch (v := v) (x := ⇑Y) (T₁ := x)
    (ν := ν1) (by linarith) hμ μ1 tail4 (fun r hr =>
      arc1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩) (fun r hr => ⟨n1 r hr, (hZY r).symm⟩)
  have t1 : x + x ∈ τ5 := m1
  have t2 : s * L - x + x ∈ τ5 := s5 (mem_insert _ _)
  have t3 : s * L + x + x ∈ τ5 := s5 (mem_insert_of_mem _ m3)
  have t4 : t * L - x + x ∈ τ5 := s5 (mem_insert_of_mem _ (s3 (mem_insert _ _)))
  have t5 : t * L + x + x ∈ τ5 := s5 (mem_insert_of_mem _ (s3 (mem_insert_of_mem _ m5)))
  obtain ⟨n, model, place, image, delay, center, h⟩ := tail5
  have hn : n ≠ 0 := by
    rintro rfl
    have h3 := h.total
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
    linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have Z0 : Z 0 = A - x • ui := by rw [hZ, timeShift_apply, zero_add, hYx]
  have Zray : Z ∈ rays v L := hZ ▸ periodicRay_shiftPath hYr (-x)
  have Zx : Z x = A := by rw [hZ, timeShift_apply, add_neg_cancel, Y0]
  have only' : ∀ u, Z u = A → ∃ m : ℤ, u = x + m * L := by
    intro u hu
    obtain ⟨m, hm⟩ := only (u + -x) (by rwa [hZ, timeShift_apply] at hu)
    exact ⟨m, by linarith⟩
  let O : DirectedOrbit v L :=
    { path := Z
      dir := ui
      radius := x
      mem := Zray
      norm_dir := huin
      radius_pos := hx
      straight := fun u hu => by
        obtain ⟨h3, h4⟩ := abs_lt.mp hu
        have h5 : Z u = Y (u + -x) := by rw [hZ, timeShift_apply]
        rw [h5, Z0, arc0 (u + -x) ⟨by linarith, by linarith⟩]
        module
      least := fun u hu heq => by
        have h3 : Z (x + u) = A := by
          have h4 := congrArg (fun w : Path => w x) heq
          change Z (x + u) = Z x at h4
          rw [h4, Zx]
        obtain ⟨m, hm⟩ := only' _ h3
        have h5 : u = m * L := by linarith
        have h6 : (0 : ℝ) < m := pos_of_mul_pos_left (h5 ▸ hu.1) hL.le
        have h7 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by rw [one_mul, ← h5]; exact hu.2) hL.le
        have h8 : 0 < m := by exact_mod_cast h6
        have h9 : m < 1 := by exact_mod_cast h7
        omega }
  have hplaces : ∀ m : Fin (r + 1), center m.castSucc = Z (lateTime L delay m) := h.places
  have hsum : x + x + ∑ m, delay m = L := by
    have h3 := h.total
    linarith
  have hlast : center (Fin.last (r + 1)) = A - x • ui := h.last
  have h0c : center 0 = A + x • uo := h.unfolds.start
  refine ⟨r, model, place, image, delay, center, O, ?_⟩
  rw [← huo, ← hui]
  refine ⟨h.unfolds, h0c, hlast, fun z => ?_, h.sign, h.pos, h.kinds, hsum, Z0, rfl, hplaces,
    ⟨-x + t₀, ?_⟩, Zx, ?_, only', ⟨μ, hμ, ?_⟩, ?_⟩
  · have h3 := motionFrom_last (r + 1) (AffineIsometryEquiv.refl ℝ Point) model place image z
    rw [h.turn, hM] at h3
    exact h3.symm
  · change Z = timeShift y (-x + t₀)
    rw [hZ, hY]
    ext1 u
    simp only [timeShift_apply, add_assoc]
  · change Z (x + x) = A + x • uo
    rw [hZY x, arc1 x ⟨hx.le, by linarith⟩]
  · refine fun m => Fin.cases ?_ (fun m => Fin.lastCases ?_ (fun m => ?_) m) m
    · have h3 : linkDelay (x + x) delay 0 = x + x := rfl
      rw [h3]
      change (tetrahedronInterior v : Set Point) ∩ Metric.ball (A - x • ui) (x + x + μ) =
        (WaveModel.wedge (dihedral v i j)).placedDomain e ∩ Metric.ball (A - x • ui) (x + x + μ)
      refine Set.ext fun z => and_congr_left fun hz => ?_
      have h4 : dist (A - x • ui) A = x := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, huin, mul_one,
          Real.norm_of_nonneg hx.le]
      have h5 := bA z (by
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z (A - x • ui) A])
      rw [he.interior hv T.cover T.A_i T.A_j
        (dihedral_mem_Ioo v hv i j T.ne_ij) h5.1 h5.2]
      rfl
    · have h3 : linkDelay (x + x) delay (Fin.last (r + 1)).succ = 0 := by
        rw [Fin.succ_last]
        exact (linkDelay_facts _ _).2.2
      have h4 : (Fin.cons (A - x • ui) center : Fin (r + 3) → Point) (Fin.last (r + 1)).succ =
          A - x • ui := by rw [Fin.cons_succ, hlast]
      have h5 : linkModels (.wedge (dihedral v i j)) model (Fin.last (r + 1)).succ = .free := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      rw [h3, h4, h5, zero_add]
      have h6 : Metric.ball (A - x • ui) μ ⊆ (tetrahedronInterior v : Set Point) := by
        rw [← hYLx]
        exact (Metric.ball_subset_ball (by linarith)).trans (n3 _ ⟨by linarith, le_rfl⟩)
      rw [inter_eq_right.mpr h6]
      exact (univ_inter _).symm
    · have h3 := (linkDelay_facts (x + x) delay).2.1 m
      have h4 : (Fin.cons (A - x • ui) center : Fin (r + 3) → Point) m.castSucc.succ =
          center m.castSucc := by rw [Fin.cons_succ]
      have h5 : linkModels (.wedge (dihedral v i j)) model m.castSucc.succ = model m := by
        simp only [linkModels, Fin.cons_succ, Fin.snoc_castSucc]
      have h6 : linkPlaces e place m.castSucc.succ = place m := by
        simp only [linkPlaces, Fin.cons_succ, Fin.snoc_castSucc]
      rw [h3, h4, h5, h6]
      exact h.agree m
  · intro z hz z0 zs
    change z = Z
    change z 0 = Z 0 at z0
    change ∀ m : Fin (r + 1), z (lateTime L delay m) = Z (lateTime L delay m) at zs
    have zat (a : ℝ) (ha : a + x ∈ τ5) : z (a + x) = Y a := by
      obtain ⟨m, hm⟩ := h.times _ ha
      have h3 : lateTime L delay m = a + x := hm
      rw [← h3, zs m, h3, hZY]
    obtain ⟨z', hz'⟩ : ∃ w, w = timeShift z x := ⟨_, rfl⟩
    have z'r : z' ∈ rays v L := hz' ▸ periodicRay_shiftPath hz x
    have z'lip := lipschitz_of_periodicRay z'r
    have z'per : Function.Periodic z' L := PeriodicRay.periodic z'r
    have z'at (a : ℝ) (ha : a + x ∈ τ5) : z' a = Y a := by
      rw [hz', timeShift_apply, zat a ha]
    have z'end : z' (L - x) = Y (L - x) := by
      rw [hz', timeShift_apply, sub_add_cancel]
      have h3 := PeriodicRay.periodic hz 0
      rw [zero_add] at h3
      rw [h3, z0, Z0, hYLx]
    -- the sides as straight lines
    have l1 : ∀ r ∈ Icc 0 (s * L), Y r = A + r • uo := arc1
    have l2 (c q : ℝ) (hc : c ∈ Icc (s * L) (t * L)) (hq : c + q ∈ Icc (s * L) (t * L)) :
        Y (c + q) = Y c + q • (L⁻¹ • C) := by
      rw [arc2 _ hq, arc2 _ hc, hW]
      change _ + ((c + q) / L) • C = _ + (c / L) • C + _
      rw [smul_smul, ← div_eq_mul_inv, add_div]
      module
    have l3 (c q : ℝ) (hc : c ∈ Icc (t * L) L) (hq : c + q ∈ Icc (t * L) L) :
        Y (c + q) = Y c + q • ui := by
      rw [arc3 _ hq, arc3 _ hc]
      module
    have l1' (c q : ℝ) (hc : c ∈ Icc 0 (s * L)) (hq : c + q ∈ Icc 0 (s * L)) :
        Y (c + q) = Y c + q • uo := by
      rw [arc1 _ hq, arc1 _ hc]
      module
    -- agreement on a segment from its ends
    have seg (a b : ℝ) (d : Point) (hd : ‖d‖ = 1) (hab : a ≤ b) (ha : z' a = Y a)
        (hb : z' b = Y b) (hline : ∀ c q, c ∈ Icc a b → c + q ∈ Icc a b → Y (c + q) = Y c + q • d) :
        ∀ r ∈ Icc a b, z' r = Y r := fun r hr => by
      have h3 (w : ℝ) (hw : w ∈ Icc a b) : Y w = Y a + (w - a) • d := by
        have h4 := hline a (w - a) ⟨le_rfl, hab⟩ (by rwa [add_sub_cancel])
        rwa [add_sub_cancel] at h4
      rw [h3 r hr]
      exact line_of_lipschitz z'lip hd ha (hb.trans (h3 b ⟨hab, le_rfl⟩)) r hr
    have w1 := seg x (s * L - x) uo huon (by linarith) (z'at x t1) (z'at _ t2)
      (fun c q hc hq => l1' c q ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    have w2 := seg (s * L + x) (t * L - x) (L⁻¹ • C) hd2 (by linarith) (z'at _ t3) (z'at _ t4)
      (fun c q hc hq => l2 c q ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    have w3 := seg (t * L + x) (L - x) ui huin (by linarith) (z'at _ t5) z'end
      (fun c q hc hq => l3 c q ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    -- continuation to the corners
    have cont (σ t₀ δ ℓ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hℓ : 0 < ℓ) (d : Point)
        (hz' : ∀ q ∈ Icc (-δ) 0, z' (t₀ + σ * q) = Y (t₀ + σ * q))
        (hback : ∀ q ∈ Icc (-δ) 0, Y (t₀ + σ * q) = Y t₀ + q • d)
        (hfor : ∀ q ∈ Icc 0 ℓ, Y (t₀ + σ * q) = Y t₀ + q • d)
        (hin : ∀ q ∈ Ico 0 ℓ, Y (t₀ + σ * q) ∈ (tetrahedronInterior v : Set Point)) :
        z' (t₀ + σ * ℓ) = Y (t₀ + σ * ℓ) := by
      have h3 := continue_line z'r hσ hδ hℓ (p := Y t₀) (d := d)
        (fun q hq => (hz' q hq).trans (hback q hq)) (fun q hq m => by
          rw [← hfor q (Ico_subset_Icc_self hq)]
          exact (mem _).mp (hin q hq) m) ℓ ⟨hℓ.le, le_rfl⟩
      rw [h3, hfor ℓ ⟨hℓ.le, le_rfl⟩]
    have cP : z' (s * L) = Y (s * L) := by
      have h3 := cont 1 (s * L - x) (s * L - x - x) x (Or.inl rfl) (by linarith) hx uo
        (fun q hq => w1 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l1' _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l1' _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact int1 _ (by linarith [hq.1]) (by linarith [hq.2]))
      rwa [one_mul, sub_add_cancel] at h3
    have c0 : z' 0 = Y 0 := by
      have back (q : ℝ) (h1 : 0 ≤ x + -1 * q) (h2 : x + -1 * q ≤ s * L) :
          Y (x + -1 * q) = Y x + q • -uo := by
        rw [l1' x (-1 * q) ⟨hx.le, by linarith⟩ ⟨h1, h2⟩]
        module
      have h3 := cont (-1) x (s * L - x - x) x (Or.inr rfl) (by linarith) hx (-uo)
        (fun q hq => w1 _ ⟨by linarith [hq.2], by linarith [hq.1]⟩)
        (fun q hq => back q (by linarith [hq.2]) (by linarith [hq.1]))
        (fun q hq => back q (by linarith [hq.2]) (by linarith [hq.1]))
        (fun q hq => int1 _ (by linarith [hq.2]) (by linarith [hq.1]))
      rwa [show x + -1 * x = 0 by ring] at h3
    have cQ : z' (t * L) = Y (t * L) := by
      have h3 := cont 1 (t * L - x) (t * L - x - (s * L + x)) x (Or.inl rfl) (by linarith) hx
        (L⁻¹ • C) (fun q hq => w2 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l2 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l2 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact int2 _ (by linarith [hq.1]) (by linarith [hq.2]))
      rwa [one_mul, sub_add_cancel] at h3
    have cL : z' L = Y L := by
      have h3 := cont 1 (L - x) (L - x - (t * L + x)) x (Or.inl rfl) (by linarith) hx ui
        (fun q hq => w3 _ ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l3 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact l3 _ q ⟨by linarith, by linarith⟩
            ⟨by linarith [hq.1], by linarith [hq.2]⟩) (fun q hq => by
          rw [one_mul]
          exact int3 _ (by linarith [hq.1]) (by linarith [hq.2]))
      rwa [one_mul, sub_add_cancel] at h3
    have all : ∀ r ∈ Icc 0 L, z' r = Y r := by
      intro r hr
      rcases le_or_gt r (s * L) with h4 | h4
      · exact seg 0 (s * L) uo huon hsL.le c0 cP (fun c q hc hq => l1' c q hc hq) r ⟨hr.1, h4⟩
      rcases le_or_gt r (t * L) with h5 | h5
      · exact seg (s * L) (t * L) (L⁻¹ • C) hd2 hstL.le cP cQ (fun c q hc hq => l2 c q hc hq) r
          ⟨h4.le, h5⟩
      · exact seg (t * L) L ui huin htL.le cQ cL (fun c q hc hq => l3 c q hc hq) r ⟨h5.le, hr.2⟩
    have zY : z' = Y := by
      ext1 u
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hL u 0
      rw [zero_add] at hn
      rw [← z'per.zsmul n u, ← hper.zsmul n u]
      exact all _ (Ico_subset_Icc_self hn)
    ext1 u
    have h3 : z u = z' (u - x) := by rw [hz', timeShift_apply, sub_add_cancel]
    have h4 : Z u = Y (u - x) := by rw [hZ, timeShift_apply, sub_eq_add_neg]
    rw [h3, h4, zY]

end HearingTetrahedra.Wave.RowEvaluation
