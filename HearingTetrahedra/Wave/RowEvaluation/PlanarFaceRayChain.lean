import HearingTetrahedra.Dirichlet.FriedrichsEnergy
import HearingTetrahedra.Wave.RowEvaluation.FeetRadius
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceChart
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayCoords
import HearingTetrahedra.Wave.RowEvaluation.PlanarFaceRayModels
import HearingTetrahedra.Wave.RowEvaluation.UnfoldedRay

/-!
# The gaps of the ray of a planar row

The ray starts shortly before the first corner of the triangle and runs once around it, inside
the face `a`. Its gaps after the passage of the active edge are free gaps along the sides and
two gaps at the corners on the mirror edges. Every gap has a local model with the face `a` as a
mirror and a doubled model without it, and the doubled models unfold the gaps to a straight ray.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.FirstActive
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {a b c d : Face} {X Y Z : Point} {L : ℝ}
  {e : Point ≃ᵃⁱ[ℝ] Point} {Q σ : ℝ} {u u₁ w : Point} {l₁ l₂ l₃ : ℝ}

/-- A coordinate of a placement that measures the distance to a face: the barycentric coordinate
of the face, and its reflection, in coordinates. -/
theorem placement_mirror (hv : AffineIndependent ℝ v) {e : Point ≃ᵃⁱ[ℝ] Point} {p : Point}
    {m : Face} {k : Fin 3}
    (h : ∀ q, ⟪grad v m, q⟫ = ‖grad v m‖ * e.linearIsometryEquiv q k) (hp : e p = 0)
    (hb : FourFacePaths.bary v m p = 0) :
    (∀ z, FourFacePaths.bary v m z = ‖grad v m‖ * e z k) ∧
      ∀ z, e (faceMirror v m z) = negCoord k (e z) := by
  have hg : 0 < ‖grad v m‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  have app (x : Point) : e x = e.linearIsometryEquiv (x - p) := by
    have h1 := e.map_vsub x p
    rwa [hp, vsub_eq_sub, vsub_eq_sub, sub_zero, eq_comm] at h1
  have coord (z : Point) : FourFacePaths.bary v m z = ‖grad v m‖ * e z k := by
    have h1 := bary_sub v m z p
    rw [hb, sub_zero, h] at h1
    rw [app]
    exact h1
  refine ⟨coord, fun z => ?_⟩
  have lin : e.linearIsometryEquiv (grad v m) = ‖grad v m‖ • EuclideanSpace.single k 1 := by
    ext i
    have h1 : e.linearIsometryEquiv (grad v m) i =
        ⟪grad v m, e.linearIsometryEquiv.symm (EuclideanSpace.single i 1)⟫ := by
      rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        EuclideanSpace.inner_single_right]
      simp
    rw [h1, h, LinearIsometryEquiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, PiLp.single_apply]
    simp only [eq_comm]
  have h2 : e (faceMirror v m z) =
      e z - (2 * FourFacePaths.bary v m z / ‖grad v m‖ ^ 2) • (‖grad v m‖ • EuclideanSpace.single k 1) := by
    rw [app, app z, faceMirror_apply, reflectFace, sub_right_comm, map_sub, map_smul, lin]
  ext i
  rw [h2, negCoord_apply, coord, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, smul_eq_mul]
  have h0 := hg.ne'
  split_ifs with hi
  · rw [hi]
    field_simp
    ring
  · ring

/-- A coordinate along a side that is positive or zero at both ends and not zero at both is
positive inside. -/
theorem bary_pos_inside (m : Face) {A B q : Point} {l s : ℝ} (hB : B = A + l • q)
    (hA0 : 0 ≤ FourFacePaths.bary v m A) (hB0 : 0 ≤ FourFacePaths.bary v m B)
    (h : 0 < FourFacePaths.bary v m A ∨ 0 < FourFacePaths.bary v m B) (hs : 0 < s) (hsl : s < l) :
    0 < FourFacePaths.bary v m (A + s • q) := by
  have hl : 0 < l := hs.trans hsl
  have key : l * FourFacePaths.bary v m (A + s • q) =
      (l - s) * FourFacePaths.bary v m A + s * FourFacePaths.bary v m B := by
    have h1 := bary_sub v m B A
    have h2 := bary_sub v m (A + s • q) A
    rw [hB, add_sub_cancel_left, real_inner_smul_right, ← hB] at h1
    rw [add_sub_cancel_left, real_inner_smul_right] at h2
    linear_combination l * h2 - s * h1
  refine pos_of_mul_pos_right (key ▸ ?_) hl.le
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hsl) h) (mul_nonneg hs.le hB0)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hsl).le hA0) (mul_pos hs h)

/-- The data of finitely many gaps of the ray in the face `a`: the models `W` of the
tetrahedron, the doubled models `Wd` with the images `gd` that unfold to the ray `P` from the
parameter `T` with the motion `G`, the path `y`, the motion `M` of the closed path, the last point
`p`, the offset `X` between time and ray parameter, the margin `μ`, the times `τ` at which gaps
start, and the sign `s` of the images. -/
structure FaceTail (v : Fin 4 → Point) (a : Face) (P y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point)
    (p : Point) (L X μ : ℝ) (τ : Set ℝ) (s : ℂ) (r : ℕ) (W : Fin r → WaveModel)
    (e : Fin r → Point ≃ᵃⁱ[ℝ] Point) (Wd : Fin r → WaveModel)
    (ed : Fin r → Point ≃ᵃⁱ[ℝ] Point) (gd : (j : Fin r) → (Wd j).images.Element)
    (dl : Fin r → ℝ) (x : Fin (r + 1) → Point) (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop where
  /-- The doubled gaps unfold to the ray. -/
  unfolds : UnfoldsTo P r Wd ed gd dl x G T
  /-- The last point. -/
  last : x (Fin.last r) = p
  /-- The motion of the closed path. -/
  turn : ∀ z, motionFrom G r Wd ed gd (Fin.last r) z = M z
  /-- The product of the signs. -/
  sign : pathSign Wd gd = s
  /-- The sum of the delays. -/
  total : T + ∑ j, dl j = L - X
  /-- The delays are positive. -/
  pos : ∀ j, 0 < dl j
  /-- The models of the tetrahedron are given by images. -/
  byImages : ∀ j, (W j).ByImages
  /-- The local models. -/
  agree : ∀ j : Fin r, AgreesNear v (W j) (e j) (x j.castSucc) (dl j + μ)
  /-- The models of the tetrahedron are the odd parts of the doubled models. -/
  doubles : ∀ j : Fin r, Doubles ((Wd j).modes (ed j)) ((W j).modes (e j)) (faceMirror v a)
    {z | 0 < FourFacePaths.bary v a z}
  /-- The points lie on the path. -/
  places : ∀ j : Fin r, x j.castSucc = y (L - ∑ i ∈ Finset.Ici j, dl i)
  /-- The times at which gaps start. -/
  times : ∀ t ∈ τ, ∃ j : Fin r, L - ∑ i ∈ Finset.Ici j, dl i = t

variable {P y : ℝ → Point} {M : Point ≃ᵃⁱ[ℝ] Point} {p : Point} {X₀ μ : ℝ} {τ : Set ℝ} {s : ℂ}

/-- There are gaps from the parameter `T` with the motion `G` to the end. -/
def HasFaceTail (v : Fin 4 → Point) (a : Face) (P y : ℝ → Point) (M : Point ≃ᵃⁱ[ℝ] Point)
    (p : Point) (L X μ : ℝ) (τ : Set ℝ) (s : ℂ) (G : Point ≃ᵃⁱ[ℝ] Point) (T : ℝ) : Prop :=
  ∃ (r : ℕ) (W : Fin r → WaveModel) (e : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (Wd : Fin r → WaveModel) (ed : Fin r → Point ≃ᵃⁱ[ℝ] Point)
    (gd : (j : Fin r) → (Wd j).images.Element) (dl : Fin r → ℝ) (x : Fin (r + 1) → Point),
      FaceTail v a P y M p L X μ τ s r W e Wd ed gd dl x G T

/-- The end of the path. -/
theorem hasFaceTail_end (h : M p = P (L - X₀)) :
    HasFaceTail v a P y M p L X₀ μ ∅ 1 M (L - X₀) := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, Fin.elim0,
    fun _ => p, ?_⟩
  exact ⟨h, rfl, fun _ => rfl, by simp [pathSign], by simp, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun t ht => (notMem_empty t ht).elim⟩

/-- A gap added in front of the others. -/
theorem HasFaceTail.cons {W₀ Wd₀ : WaveModel} {e₀ ed₀ G : Point ≃ᵃⁱ[ℝ] Point}
    {g₀ : Wd₀.images.Element} {a₀ T : ℝ}
    (h : HasFaceTail v a P y M p L X₀ μ τ s ((imageMotion Wd₀.images ed₀ g₀).trans G) (T + a₀))
    {x₀ x₁ : Point} (hx₀ : G x₀ = P T)
    (hx₁ : G (imageMotion Wd₀.images ed₀ g₀ x₁) = P (T + a₀)) (hW : Wd₀.ByImages)
    (ha : 0 < a₀) (hc₀ : ed₀ ⁻¹' Wd₀.images.chamber ∈ 𝓝 x₀)
    (hc₁ : ed₀ ⁻¹' Wd₀.images.chamber ∈ 𝓝 x₁) (hne : ∀ h, h ≠ g₀ →
      imageMotion Wd₀.images ed₀ h x₁ ≠ imageMotion Wd₀.images ed₀ g₀ x₁)
    (hW₀ : W₀.ByImages) (hagree : AgreesNear v W₀ e₀ x₀ (a₀ + μ))
    (hdouble : Doubles (Wd₀.modes ed₀) (W₀.modes e₀) (faceMirror v a)
      {z | 0 < FourFacePaths.bary v a z})
    (hy : x₀ = y (T + X₀)) :
    HasFaceTail v a P y M p L X₀ μ (insert (T + X₀) τ) (imageSign Wd₀.images g₀ * s) G T := by
  obtain ⟨r, W, e, Wd, ed, gd, dl, x, h⟩ := h
  have h0 : x 0 = x₁ := by
    apply (imageMotion Wd₀.images ed₀ g₀).injective
    apply G.injective
    exact h.unfolds.start.trans hx₁.symm
  subst h0
  have htime : L - ∑ i ∈ Finset.Ici 0, (Fin.cons a₀ dl : Fin (r + 1) → ℝ) i = T + X₀ := by
    rw [sum_Ici_zero_cons]
    linarith [h.total]
  refine ⟨r + 1, Fin.cons W₀ W, Fin.cons e₀ e, Fin.cons Wd₀ Wd, Fin.cons ed₀ ed,
    Fin.cons (α := fun j => ((Fin.cons Wd₀ Wd : Fin (r + 1) → WaveModel) j).images.Element) g₀ gd,
      Fin.cons a₀ dl, Fin.cons x₀ x, ⟨?_, h.last, h.turn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hx₀, hW, ha, hc₀, hc₁, hne, h.unfolds⟩
  · rw [pathSign, Fin.prod_univ_succ]
    exact congrArg₂ (· * ·) rfl h.sign
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    linarith [h.total]
  · exact fun j => Fin.cases ha h.pos j
  · exact fun j => Fin.cases hW₀ h.byImages j
  · exact fun j => Fin.cases hagree h.agree j
  · exact fun j => Fin.cases hdouble h.doubles j
  · refine fun j => Fin.cases ?_ (fun j => ?_) j
    · rw [htime]
      exact hy
    · rw [sum_Ici_cons]
      exact h.places j
  · rintro t (rfl | ht)
    · exact ⟨0, htime⟩
    · obtain ⟨j, hj⟩ := h.times t ht
      exact ⟨j.succ, by rw [sum_Ici_cons, hj]⟩

/-- A free gap along the face added in front of the others. -/
theorem HasFaceTail.free (hv : AffineIndependent ℝ v) {e : Point ≃ᵃⁱ[ℝ] Point} {q : Point}
    (hfoot : e q = 0) (hq : FourFacePaths.bary v a q = 0)
    (hgrad : ∀ z, ⟪grad v a, z⟫ = ‖grad v a‖ * e.linearIsometryEquiv z 1)
    {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ T : ℝ}
    (h : HasFaceTail v a P y M p L X₀ μ τ s G (T + a₀)) {x₀ x₁ : Point} (hx₀ : G x₀ = P T)
    (hx₁ : G x₁ = P (T + a₀)) (ha : 0 < a₀)
    (hball : ∀ z ∈ Metric.ball x₀ (a₀ + μ), ∀ m, m ≠ a → 0 < FourFacePaths.bary v m z)
    (hy : x₀ = y (T + X₀)) :
    HasFaceTail v a P y M p L X₀ μ (insert (T + X₀) τ) s G T := by
  have hG : (imageMotion WaveModel.free.images e ()).trans G = G := by
    ext1 z
    change G (e.symm (e z)) = G z
    rw [e.symm_apply_apply]
  have hg : 0 < ‖grad v a‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv a)
  obtain ⟨coord, mirror⟩ := placement_mirror hv hgrad hfoot hq
  have pos (z : Point) : 0 < FourFacePaths.bary v a z ↔ 0 < e z 1 := by
    rw [coord, mul_pos_iff_of_pos_left hg]
  have agree : AgreesNear v (.image 0) e x₀ (a₀ + μ) := by
    refine Set.ext fun z => and_congr_left fun hz => ?_
    change z ∈ (tetrahedronInterior v : Set Point) ↔ e z ∈ (WaveModel.image 0).images.chamber
    rw [mem_chamber_half, ← pos, SetLike.mem_coe,
      ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    refine ⟨fun h => h a, fun h m => ?_⟩
    rcases eq_or_ne m a with rfl | hm
    · exact h
    · exact hball z hz m hm
  have dbl := doubles_free e (S := faceMirror v a) (H := {z | 0 < FourFacePaths.bary v a z}) mirror pos
  have key := HasFaceTail.cons (W₀ := .image 0) (Wd₀ := .free) (e₀ := e) (ed₀ := e) (G := G)
    (g₀ := ()) (hG.symm ▸ h) (x₀ := x₀) (x₁ := x₁) hx₀ (by
      change G (e.symm (e x₁)) = P (T + a₀)
      rwa [e.symm_apply_apply]) trivial ha univ_mem univ_mem (fun g hg => (hg rfl).elim)
    trivial agree dbl hy
  have h1 : imageSign WaveModel.free.images () = 1 := by
    change (((1 : ℤˣ) : ℤ) : ℂ) = 1
    simp
  rwa [h1, one_mul] at key

/-- Finitely many free gaps of the same length added in front of the others. -/
theorem HasFaceTail.free_many (hv : AffineIndependent ℝ v) {e : Point ≃ᵃⁱ[ℝ] Point} {q : Point}
    (hfoot : e q = 0) (hq : FourFacePaths.bary v a q = 0)
    (hgrad : ∀ z, ⟪grad v a, z⟫ = ‖grad v a‖ * e.linearIsometryEquiv z 1)
    {G : Point ≃ᵃⁱ[ℝ] Point} {a₀ : ℝ} (ha : 0 < a₀) {x : ℝ → Point} :
    ∀ (n : ℕ) {T : ℝ}, HasFaceTail v a P y M p L X₀ μ τ s G (T + n * a₀) →
      (∀ m ≤ n, G (x (T + m * a₀)) = P (T + m * a₀)) →
      (∀ m < n, (∀ z ∈ Metric.ball (x (T + m * a₀)) (a₀ + μ), ∀ f, f ≠ a →
          0 < FourFacePaths.bary v f z) ∧ x (T + m * a₀) = y (T + m * a₀ + X₀)) →
        ∃ τ' : Set ℝ, HasFaceTail v a P y M p L X₀ μ τ' s G T ∧ τ ⊆ τ' ∧
          (0 < n → T + X₀ ∈ τ')
  | 0, T, h, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨τ, h, subset_rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  | n + 1, T, h, hG, hx => by
    have hstep (m : ℕ) : T + a₀ + m * a₀ = T + (m + 1 : ℕ) * a₀ := by
      push_cast
      ring
    obtain ⟨τ', h1, h2, -⟩ := HasFaceTail.free_many hv hfoot hq hgrad ha (x := x) n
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
    exact ⟨_, h1.free hv hfoot hq hgrad h5 h6 ha h4.1 h4.2,
      h2.trans (subset_insert _ _), fun _ => Or.inl rfl⟩

/-- A free stretch of a side added in front of the others. -/
theorem HasFaceTail.stretch (hv : AffineIndependent ℝ v) {e : Point ≃ᵃⁱ[ℝ] Point} {q : Point}
    (hfoot : e q = 0) (hq : FourFacePaths.bary v a q = 0)
    (hgrad : ∀ z, ⟪grad v a, z⟫ = ‖grad v a‖ * e.linearIsometryEquiv z 1)
    {G : Point ≃ᵃⁱ[ℝ] Point} {x : ℝ → Point} {T₁ T₂ ν : ℝ} (hT : T₁ < T₂) (hμ : 0 < μ)
    (hμν : 2 * μ ≤ ν)
    (h : HasFaceTail v a P y M p L X₀ μ τ s G T₂)
    (hG : ∀ T ∈ Icc T₁ T₂, G (x T) = P T)
    (hx : ∀ T ∈ Icc T₁ T₂, (∀ z ∈ Metric.ball (x T) ν, ∀ f, f ≠ a →
      0 < FourFacePaths.bary v f z) ∧ x T = y (T + X₀)) :
    ∃ τ' : Set ℝ, HasFaceTail v a P y M p L X₀ μ τ' s G T₁ ∧ τ ⊆ τ' ∧ T₁ + X₀ ∈ τ' := by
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
  obtain ⟨τ', h1, h2, h3⟩ := HasFaceTail.free_many hv hfoot hq hgrad ha (x := x) n (T := T₁)
    (by rwa [hend]) (fun m hm => hG _ (mem m hm)) (fun m hm => by
      have h4 := hx _ (mem m hm.le)
      refine ⟨fun z hz => h4.1 z (Metric.ball_subset_ball ?_ hz), h4.2⟩
      linarith)
  exact ⟨τ', h1, h2, h3 (Nat.cast_pos.mp hn0)⟩

/-- A gap at a corner on a mirror edge added in front of the others. -/
theorem HasFaceTail.corner (hv : AffineIndependent ℝ v) {m f g : Face}
    (hcover : ∀ n : Face, n = m ∨ n = a ∨ n = f ∨ n = g) (hma : m ≠ a)
    (hright : dihedral v m a = Real.pi / 2) {em : Point ≃ᵃⁱ[ℝ] Point} {K : Point}
    (hem : EdgePlacement v m a K em) (hKm : FourFacePaths.bary v m K = 0) (hKa : FourFacePaths.bary v a K = 0)
    {G G' : Point ≃ᵃⁱ[ℝ] Point} (hG' : ∀ z, G' z = G (faceMirror v m z)) {a₀ T : ℝ}
    (h : HasFaceTail v a P y M p L X₀ μ τ s G' (T + a₀)) {x₀ x₁ : Point} (hx₀ : G x₀ = P T)
    (hx₁ : G' x₁ = P (T + a₀)) (ha : 0 < a₀) (hm₀ : 0 < FourFacePaths.bary v m x₀)
    (hm₁ : 0 < FourFacePaths.bary v m x₁)
    (hf : ∀ z ∈ Metric.ball x₀ (a₀ + μ), 0 < FourFacePaths.bary v f z)
    (hg : ∀ z ∈ Metric.ball x₀ (a₀ + μ), 0 < FourFacePaths.bary v g z)
    (hy : x₀ = y (T + X₀)) :
    HasFaceTail v a P y M p L X₀ μ (insert (T + X₀) τ) (-s) G T := by
  obtain ⟨coordm, mirrorm⟩ := placement_mirror (k := 1) hv hem.grad_i hem.foot hKm
  have grada (z : Point) : ⟪grad v a, z⟫ = ‖grad v a‖ * em.linearIsometryEquiv z 0 := by
    rw [hem.grad_j, hright, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
      sub_zero]
  obtain ⟨coorda, mirrora⟩ := placement_mirror hv grada hem.foot hKa
  have gpos (n : Face) : 0 < ‖grad v n‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv n)
  have posa (z : Point) : 0 < FourFacePaths.bary v a z ↔ 0 < em z 0 := by
    rw [coorda, mul_pos_iff_of_pos_left (gpos a)]
  have posm (z : Point) : 0 < FourFacePaths.bary v m z ↔ 0 < em z 1 := by
    rw [coordm, mul_pos_iff_of_pos_left (gpos m)]
  have motion : (imageMotion (WaveModel.image 0).images em mirrorElement).trans G = G' := by
    ext1 z
    rw [hG']
    change G (imageMotion (WaveModel.image 0).images em mirrorElement z) = G (faceMirror v m z)
    congr 1
    apply em.injective
    rw [apply_imageMotion, action_mirrorElement, mirrorm]
  have agree : AgreesNear v (.image 1) em x₀ (a₀ + μ) := by
    refine Set.ext fun z => and_congr_left fun hz => ?_
    have h2 := hem.interior hv hcover hKm hKa (dihedral_mem_Ioo v hv m a hma) (hf z hz) (hg z hz)
    rw [h2, hright]
    change em z ∈ wedgeSet (Real.pi / 2) ↔ em z ∈ wedgeSet (Real.pi / ((1 + 1 : ℕ) : ℝ))
    norm_num
  have dbl := doubles_half em (S := faceMirror v a) (H := {z | 0 < FourFacePaths.bary v a z}) mirrora posa
  have chamber (z : Point) (hz : 0 < FourFacePaths.bary v m z) :
      em ⁻¹' (WaveModel.image 0).images.chamber ∈ 𝓝 z := by
    have h1 : em ⁻¹' (WaveModel.image 0).images.chamber = {z | 0 < em z 1} :=
      Set.ext fun z => mem_chamber_half (em z)
    rw [h1]
    exact (isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 1).comp em.continuous)).mem_nhds ((posm z).mp hz)
  have ne : ∀ h, h ≠ mirrorElement → imageMotion (WaveModel.image 0).images em h x₁ ≠
      imageMotion (WaveModel.image 0).images em mirrorElement x₁ := by
    intro h hh heq
    have h1 := congrArg em heq
    rw [apply_imageMotion, apply_imageMotion, action_of_ne_mirrorElement hh,
      action_mirrorElement] at h1
    have h2 := congrArg (fun q : Point => q 1) h1
    simp only [negCoord_apply, if_true] at h2
    linarith [(posm x₁).mp hm₁]
  have key := HasFaceTail.cons (W₀ := .image 1) (Wd₀ := .image 0) (e₀ := em) (ed₀ := em) (G := G)
    (g₀ := mirrorElement) (motion.symm ▸ h) (x₀ := x₀) (x₁ := x₁) hx₀ (by
      rw [← hx₁, ← motion]
      rfl) trivial ha (chamber x₀ hm₀) (chamber x₁ hm₁) ne trivial agree dbl hy
  rwa [sign_mirrorElement, neg_one_mul] at key

namespace PlanarTriangle

variable (T : PlanarTriangle v a b c d X Y Z L e Q σ u u₁ w l₁ l₂ l₃)

include T

/-- **The gaps of the ray of a planar triangle.** For every small distance `x` of the start before
the first corner, the part of the path after the passage of the active edge is divided into gaps
with local models and doubled models. The doubled gaps unfold to the ray `X + t u`, the motion of
the closed path is the product of the two mirrors, the sign is `1`, the delays add to
`L - 2 x`, and the path is visited at two times on every side. -/
theorem exists_gaps : ∃ x₁ : ℝ, 0 < x₁ ∧ 8 * x₁ ≤ l₁ ∧ 8 * x₁ ≤ l₂ ∧ 8 * x₁ ≤ l₃ ∧
    ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ y : ℝ → Point,
      (∀ t ∈ Icc 0 l₁, y (x + t) = X + t • u) →
      (∀ t ∈ Icc 0 l₂, y (x + l₁ + t) = Y + t • u₁) →
      (∀ t ∈ Icc 0 (l₃ - x), y (x + l₁ + l₂ + t) = Z + t • w) →
      ∃ μ : ℝ, 0 < μ ∧
        AgreesNear v (.wedge (dihedral v a b)) e (X - x • w) (2 * x + μ) ∧
        AgreesNear v (.image 0) e (X - x • w) μ ∧
        mirrorMotion v c d (X - x • w) = X + (L - x) • u ∧
        ∃ τ : Set ℝ, HasFaceTail v a (fun t => X + t • u) y (mirrorMotion v c d) (X - x • w) L x
            μ τ 1 (AffineIsometryEquiv.refl ℝ Point) x ∧
          2 * x ∈ τ ∧ l₁ ∈ τ ∧ l₁ + 2 * x ∈ τ ∧ l₁ + l₂ ∈ τ ∧ l₁ + l₂ + 2 * x ∈ τ := by
  have hv := T.independent
  have f := T.four
  obtain ⟨Xa, Xb, Xc, Xd⟩ := T.X_bary
  obtain ⟨Ya, Yb, Yc, Yd⟩ := T.Y_bary
  obtain ⟨Za, Zb, Zc, Zd⟩ := T.Z_bary
  have gpos (n : Face) : 0 < ‖grad v n‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv n)
  have cover : ∀ n : Face, n = a ∨ n = b ∨ n = c ∨ n = d := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := f
    have all : ∀ p q r s n : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        n = p ∨ n = q ∨ n = r ∨ n = s := by decide
    exact fun n => all a b c d n hab hac had hbc hbd hcd
  have radius : ∀ (m : Face) (K : Point), 0 < FourFacePaths.bary v m K → ∃ R : ℝ, 0 < R ∧
      R * ‖grad v m‖ ≤ FourFacePaths.bary v m K := by
    intro m K h
    exact ⟨_, div_pos h (gpos m), (div_mul_cancel₀ _ (gpos m).ne').le⟩
  obtain ⟨R₁, p1, q1⟩ := radius c X Xc
  obtain ⟨R₂, p2, q2⟩ := radius d X Xd
  obtain ⟨R₃, p3, q3⟩ := radius b Y Yb
  obtain ⟨R₄, p4, q4⟩ := radius d Y Yd
  obtain ⟨R₅, p5, q5⟩ := radius b Z Zb
  obtain ⟨R₆, p6, q6⟩ := radius c Z Zc
  have small : ∃ R : ℝ, 0 < R ∧ R ≤ R₁ ∧ R ≤ R₂ ∧ R ≤ R₃ ∧ R ≤ R₄ ∧ R ≤ R₅ ∧ R ≤ R₆ ∧
      R ≤ l₁ ∧ R ≤ l₂ ∧ R ≤ l₃ := by
    refine ⟨min R₁ (min R₂ (min R₃ (min R₄ (min R₅ (min R₆ (min l₁ (min l₂ l₃))))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨p1, p2, p3, p4, p5, p6, T.pos₁, T.pos₂, T.pos₃⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨R, hR, r1, r2, r3, r4, r5, r6, s1, s2, s3⟩ := small
  have near (m : Face) (K : Point) (R' : ℝ) (hR' : R ≤ R') (h : R' * ‖grad v m‖ ≤
      FourFacePaths.bary v m K) : ∀ z ∈ Metric.ball K R, 0 < FourFacePaths.bary v m z :=
    bary_pos_on_ball hv m ((mul_le_mul_of_nonneg_right hR' (gpos m).le).trans h)
  refine ⟨R / 8, by positivity, by linarith, by linarith, by linarith,
    fun x hx hxR y y1 y2 y3 => ?_⟩
  have h8 : 8 * x ≤ R := by linarith
  -- the free stretches lie inside the sides
  set U : Set Point := {z | ∀ m, m ≠ a → 0 < FourFacePaths.bary v m z} with hU
  have hUo : IsOpen U := by
    have h : U = ⋂ m ∈ {m : Face | m ≠ a}, {z | 0 < FourFacePaths.bary v m z} := by
      ext z
      simp [hU]
    have cont (m : Face) : Continuous fun z => FourFacePaths.bary v m z := by
      have h : (fun z => FourFacePaths.bary v m z) =
          fun z => FourFacePaths.bary v m X + ⟪grad v m, z - X⟫ := by
        funext z
        rw [← bary_sub]
        ring
      rw [h]
      fun_prop
    rw [h]
    exact (Set.toFinite _).isOpen_biInter fun m _ => isOpen_lt continuous_const (cont m)
  have inside (A B q : Point) (l t : ℝ) (hB : B = A + l • q)
      (h : ∀ m, m ≠ a → 0 ≤ FourFacePaths.bary v m A ∧ 0 ≤ FourFacePaths.bary v m B ∧
        (0 < FourFacePaths.bary v m A ∨ 0 < FourFacePaths.bary v m B)) (ht : 0 < t) (htl : t < l) :
      A + t • q ∈ U := fun m hm =>
    bary_pos_inside m hB (h m hm).1 (h m hm).2.1 (h m hm).2.2 ht htl
  have side₁ : ∀ m, m ≠ a → 0 ≤ FourFacePaths.bary v m X ∧ 0 ≤ FourFacePaths.bary v m Y ∧
      (0 < FourFacePaths.bary v m X ∨ 0 < FourFacePaths.bary v m Y) := by
    intro m hm
    rcases cover m with rfl | rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact ⟨Xb.ge, Yb.le, Or.inr Yb⟩
    · exact ⟨Xc.le, Yc.ge, Or.inl Xc⟩
    · exact ⟨Xd.le, Yd.le, Or.inl Xd⟩
  have side₂ : ∀ m, m ≠ a → 0 ≤ FourFacePaths.bary v m Y ∧ 0 ≤ FourFacePaths.bary v m Z ∧
      (0 < FourFacePaths.bary v m Y ∨ 0 < FourFacePaths.bary v m Z) := by
    intro m hm
    rcases cover m with rfl | rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact ⟨Yb.le, Zb.le, Or.inl Yb⟩
    · exact ⟨Yc.ge, Zc.le, Or.inr Zc⟩
    · exact ⟨Yd.le, Zd.ge, Or.inl Yd⟩
  have side₃ : ∀ m, m ≠ a → 0 ≤ FourFacePaths.bary v m Z ∧ 0 ≤ FourFacePaths.bary v m X ∧
      (0 < FourFacePaths.bary v m Z ∨ 0 < FourFacePaths.bary v m X) := by
    intro m hm
    rcases cover m with rfl | rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact ⟨Zb.le, Xb.ge, Or.inl Zb⟩
    · exact ⟨Zc.le, Xc.le, Or.inl Zc⟩
    · exact ⟨Zd.ge, Xd.le, Or.inr Xd⟩
  have l1 : 8 * x ≤ l₁ := by linarith
  have l2 : 8 * x ≤ l₂ := by linarith
  have l3 : 8 * x ≤ l₃ := by linarith
  have hL := T.length
  obtain ⟨ν₁, n1, b1⟩ := exists_ball_subset hUo (γ := fun t => X + t • u) (by fun_prop)
    (a := x) (b := l₁ - x) (fun t ht => inside X Y u l₁ t T.side₁ side₁
      (hx.trans_le ht.1) (lt_of_le_of_lt ht.2 (by linarith)))
  obtain ⟨ν₂, n2, b2⟩ := exists_ball_subset hUo (γ := fun t => Y + t • u₁) (by fun_prop)
    (a := x) (b := l₂ - x) (fun t ht => inside Y Z u₁ l₂ t T.side₂ side₂
      (hx.trans_le ht.1) (lt_of_le_of_lt ht.2 (by linarith)))
  obtain ⟨ν₃, n3, b3⟩ := exists_ball_subset hUo (γ := fun t => Z + t • w) (by fun_prop)
    (a := x) (b := l₃ - x) (fun t ht => inside Z X w l₃ t T.side₃ side₃
      (hx.trans_le ht.1) (lt_of_le_of_lt ht.2 (by linarith)))
  obtain ⟨μ, hμ, m1, m2, m3, mx⟩ : ∃ μ : ℝ, 0 < μ ∧ 2 * μ ≤ ν₁ ∧ 2 * μ ≤ ν₂ ∧ 2 * μ ≤ ν₃ ∧
      μ ≤ x := by
    refine ⟨min (ν₁ / 2) (min (ν₂ / 2) (min (ν₃ / 2) x)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨half_pos n1, half_pos n2, half_pos n3, hx⟩
    · linarith [min_le_left (ν₁ / 2) (min (ν₂ / 2) (min (ν₃ / 2) x))]
    · linarith [(min_le_right (ν₁ / 2) (min (ν₂ / 2) (min (ν₃ / 2) x))).trans (min_le_left _ _)]
    · linarith [(min_le_right (ν₁ / 2) (min (ν₂ / 2) (min (ν₃ / 2) x))).trans
        ((min_le_right _ _).trans (min_le_left _ _))]
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the unit sides and the mirrors
  have norm_dist (K q : Point) (hq : ‖q‖ = 1) (t : ℝ) (ht : 0 ≤ t) : dist (K + t • q) K = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hq, mul_one, Real.norm_of_nonneg ht]
  have corner_ball (K q : Point) (hq : ‖q‖ = 1) (t ρ : ℝ) (ht : |t| = x) (hρ : ρ ≤ 2 * x + μ) :
      Metric.ball (K + t • q) ρ ⊆ Metric.ball K R := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hq, mul_one, Real.norm_eq_abs, ht]
    linarith
  have invol (m : Face) (q : Point) : faceTurn v m (faceTurn v m q) = q :=
    Submodule.reflection_reflection _ q
  -- the placements at the two corners
  obtain ⟨ec, hec⟩ := exists_edgePlacement hv f.ac.symm Yc Ya
  obtain ⟨ed, hed⟩ := exists_edgePlacement hv f.ad.symm Zd Za
  have swap (i j : Face) : dihedral v i j = dihedral v j i := by
    rw [TetraGram.dihedral, TetraGram.dihedral, InnerProductGeometry.angle_comm]
  -- the motion of the closed path at the last point
  have hturn : mirrorMotion v c d (X - x • w) = X + (L - x) • u := by
    have h1 := (mirrorMotion v c d).map_vadd X ((-x) • w)
    rw [map_smul, T.motion_velocity, T.motion_corner] at h1
    simp only [vadd_eq_add] at h1
    have h2 : X - x • w = (-x) • w + X := by
      rw [neg_smul]
      abel
    rw [h2, h1]
    module
  -- the path, from the end backward
  have P0 : ∀ z, mirrorMotion v c d z = faceMirror v c (faceMirror v d z) := fun _ => rfl
  have h0 : HasFaceTail v a (fun t => X + t • u) y (mirrorMotion v c d) (X - x • w) L x μ ∅ 1
      (mirrorMotion v c d) (L - x) := hasFaceTail_end hturn
  -- the third side
  obtain ⟨τ₁, h1, -, t1⟩ := HasFaceTail.stretch hv T.placement.foot Xa T.placement.grad_i
    (x := fun t => Z + (t - (l₁ + l₂)) • w) (T₁ := l₁ + l₂ + x) (T₂ := L - x) (ν := ν₃)
    (by linarith) hμ m3 h0 (fun t _ => by
      have e1 : faceMirror v d (Z + (t - (l₁ + l₂)) • w) = Y + (l₂ + (t - (l₁ + l₂))) • u₁ := by
        rw [faceMirror_line d Zd, T.reflect_d, invol, T.side₂, add_smul, add_assoc]
      rw [P0, e1, faceMirror_line c Yc, T.reflect_c, invol, T.side₁, add_assoc, ← add_smul]
      congr 2
      ring)
    (fun t ht => by
      have hm : t - (l₁ + l₂) ∈ Icc x (l₃ - x) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨fun z hz => b3 _ hm hz, ?_⟩
      have h2 := y3 (t - (l₁ + l₂)) ⟨hx.le.trans hm.1, hm.2⟩
      rw [← h2]
      congr 1
      ring)
  -- the corner on the faces `a` and `d`
  have h2 := HasFaceTail.corner hv (m := d) (f := b) (g := c)
    (fun n => by rcases cover n with h | h | h | h <;> simp [h]) f.ad.symm
    ((swap d a).trans T.right_d) hed Zd Za (G := faceMirror v c) (G' := mirrorMotion v c d)
    P0 (a₀ := 2 * x) (T := l₁ + l₂ - x) (by
      have e1 : l₁ + l₂ - x + 2 * x = l₁ + l₂ + x := by ring
      rwa [e1])
    (x₀ := Z + (-x) • u₁) (x₁ := Z + x • w) (by
      have e1 : Z + (-x) • u₁ = Y + (l₂ - x) • u₁ := by
        rw [T.side₂, add_assoc, ← add_smul, ← sub_eq_add_neg]
      rw [e1, faceMirror_line c Yc, T.reflect_c, invol, T.side₁, add_assoc, ← add_smul]
      congr 2
      ring)
    (by
      have e1 : faceMirror v d (Z + x • w) = Y + (l₂ + x) • u₁ := by
        rw [faceMirror_line d Zd, T.reflect_d, invol, T.side₂, add_smul, add_assoc]
      rw [P0, e1, faceMirror_line c Yc, T.reflect_c, invol, T.side₁, add_assoc, ← add_smul]
      congr 2
      ring)
    (by positivity) (by
      have e1 : Z + (-x) • u₁ = Y + (l₂ - x) • u₁ := by
        rw [T.side₂, add_assoc, ← add_smul, ← sub_eq_add_neg]
      rw [e1]
      have h3 := inside Y Z u₁ l₂ (l₂ - x) T.side₂ side₂ (by linarith) (by linarith)
      exact h3 d f.ad.symm)
    (by
      have h3 := inside Z X w l₃ x T.side₃ side₃ hx (by linarith)
      exact h3 d f.ad.symm)
    (fun z hz => near b Z R₅ r5 q5 z
      (corner_ball Z u₁ T.norm_u₁ (-x) _ (by rw [abs_neg, abs_of_pos hx]) le_rfl hz))
    (fun z hz => near c Z R₆ r6 q6 z
      (corner_ball Z u₁ T.norm_u₁ (-x) _ (by rw [abs_neg, abs_of_pos hx]) le_rfl hz))
    (by
      have h3 := y2 (l₂ - x) ⟨by linarith, by linarith⟩
      have e1 : Z + (-x) • u₁ = Y + (l₂ - x) • u₁ := by
        rw [T.side₂, add_assoc, ← add_smul, ← sub_eq_add_neg]
      rw [e1, ← h3]
      congr 1
      ring)
  -- the second side
  obtain ⟨τ₃, h3, s3', t3⟩ := HasFaceTail.stretch hv T.placement.foot Xa T.placement.grad_i
    (x := fun t => Y + (t - l₁) • u₁) (T₁ := l₁ + x) (T₂ := l₁ + l₂ - x) (ν := ν₂)
    (by linarith) hμ m2 h2 (fun t _ => by
      rw [faceMirror_line c Yc, T.reflect_c, invol, T.side₁, add_assoc, ← add_smul]
      congr 2
      ring)
    (fun t ht => by
      have hm : t - l₁ ∈ Icc x (l₂ - x) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨fun z hz => b2 _ hm hz, ?_⟩
      have h4 := y2 (t - l₁) ⟨hx.le.trans hm.1, hm.2.trans (by linarith)⟩
      rw [← h4]
      congr 1
      ring)
  -- the corner on the faces `a` and `c`
  have h4 := HasFaceTail.corner hv (m := c) (f := b) (g := d)
    (fun n => by rcases cover n with h | h | h | h <;> simp [h]) f.ac.symm
    ((swap c a).trans T.right_c) hec Yc Ya (G := AffineIsometryEquiv.refl ℝ Point)
    (G' := faceMirror v c) (fun _ => rfl) (a₀ := 2 * x) (T := l₁ - x) (by
      have e1 : l₁ - x + 2 * x = l₁ + x := by ring
      rwa [e1])
    (x₀ := Y + (-x) • u) (x₁ := Y + x • u₁) (by
      change Y + (-x) • u = X + (l₁ - x) • u
      rw [T.side₁, add_assoc, ← add_smul, ← sub_eq_add_neg])
    (by
      rw [faceMirror_line c Yc, T.reflect_c, invol, T.side₁, add_assoc, ← add_smul]
      congr 2
      ring)
    (by positivity) (by
      have e1 : Y + (-x) • u = X + (l₁ - x) • u := by
        rw [T.side₁, add_assoc, ← add_smul, ← sub_eq_add_neg]
      rw [e1]
      have h5 := inside X Y u l₁ (l₁ - x) T.side₁ side₁ (by linarith) (by linarith)
      exact h5 c f.ac.symm)
    (by
      have h5 := inside Y Z u₁ l₂ x T.side₂ side₂ hx (by linarith)
      exact h5 c f.ac.symm)
    (fun z hz => near b Y R₃ r3 q3 z
      (corner_ball Y u T.norm_u (-x) _ (by rw [abs_neg, abs_of_pos hx]) le_rfl hz))
    (fun z hz => near d Y R₄ r4 q4 z
      (corner_ball Y u T.norm_u (-x) _ (by rw [abs_neg, abs_of_pos hx]) le_rfl hz))
    (by
      have h5 := y1 (l₁ - x) ⟨by linarith, by linarith⟩
      have e1 : Y + (-x) • u = X + (l₁ - x) • u := by
        rw [T.side₁, add_assoc, ← add_smul, ← sub_eq_add_neg]
      rw [e1, ← h5]
      congr 1
      ring)
  rw [neg_neg] at h4
  -- the first side
  obtain ⟨τ₅, h5, s5, t5⟩ := HasFaceTail.stretch hv T.placement.foot Xa T.placement.grad_i
    (x := fun t => X + t • u) (T₁ := x) (T₂ := l₁ - x) (ν := ν₁)
    (by linarith) hμ m1 h4 (fun t _ => rfl)
    (fun t ht => by
      refine ⟨fun z hz => b1 _ ht hz, ?_⟩
      have h6 := y1 t ⟨hx.le.trans ht.1, ht.2.trans (by linarith)⟩
      rw [← h6, add_comm])
  have wedge : AgreesNear v (.wedge (dihedral v a b)) e (X - x • w) (2 * x + μ) := by
    have h6 := planarFace_edge_model hv f.ab cover T.placement Xa Xb (R := R)
      (near c X R₁ r1 q1) (near d X R₂ r2 q2)
    have sub : Metric.ball (X - x • w) (2 * x + μ) ⊆ Metric.ball X R := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact corner_ball X w T.norm_w (-x) _ (by rw [abs_neg, abs_of_pos hx]) le_rfl
    refine Set.ext fun z => and_congr_left fun hz => ?_
    exact (and_congr_left_iff.mp (iff_of_eq (congrArg (z ∈ ·) h6))) (sub hz)
  have face : AgreesNear v (.image 0) e (X - x • w) μ := by
    obtain ⟨coord, -⟩ := placement_mirror hv T.placement.grad_i T.placement.foot Xa
    have p0 : X - x • w = Z + (l₃ - x) • w := by
      conv_lhs => rw [T.side₃]
      rw [add_sub_assoc, ← sub_smul]
    refine Set.ext fun z => and_congr_left fun hz => ?_
    change z ∈ (tetrahedronInterior v : Set Point) ↔ e z ∈ (WaveModel.image 0).images.chamber
    rw [mem_chamber_half, ← mul_pos_iff_of_pos_left (gpos a), ← coord, SetLike.mem_coe,
      ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv]
    refine ⟨fun h => h a, fun h m => ?_⟩
    rcases eq_or_ne m a with rfl | hm
    · exact h
    · rw [p0] at hz
      exact b3 (l₃ - x) ⟨by linarith, le_rfl⟩ (Metric.ball_subset_ball (by linarith) hz) m hm
  have ex1 : x + x = 2 * x := by ring
  have ex2 : l₁ - x + x = l₁ := by ring
  have ex3 : l₁ + x + x = l₁ + 2 * x := by ring
  have ex4 : l₁ + l₂ - x + x = l₁ + l₂ := by ring
  have ex5 : l₁ + l₂ + x + x = l₁ + l₂ + 2 * x := by ring
  refine ⟨μ, hμ, wedge, face, hturn, τ₅, h5, ex1 ▸ t5, ?_, ?_, ?_, ?_⟩
  · exact s5 (Or.inl ex2.symm)
  · exact s5 (mem_insert_of_mem _ (ex3 ▸ t3))
  · exact s5 (mem_insert_of_mem _ (s3' (Or.inl ex4.symm)))
  · exact s5 (mem_insert_of_mem _ (s3' (mem_insert_of_mem _ (ex5 ▸ t1))))

end PlanarTriangle

end HearingTetrahedra.Wave.RowEvaluation
