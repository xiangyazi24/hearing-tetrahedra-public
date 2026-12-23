import HearingTetrahedra.Wave.ImageEvaluation.UnfoldedChain
import HearingTetrahedra.Wave.ImageEvaluation.ContactGroup
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.SectionWeights

/-!
# Chains with marks on the faces

Near an open face the group of a model contains the mirror of the face. If a weight is even under
this mirror in one mark, the restriction of that mark to the side of the face contributes a factor
one half, and the trace of the chain is a finite sum of chains of free waves.
-/

noncomputable section

open Set Filter MeasureTheory Function TopologicalSpace
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ForbiddenTrace HearingTetrahedra.FourFacePaths
open HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point}

/-- The gradient of a barycentric coordinate does not vanish. -/
theorem grad_ne_zero_of_independent (hv : AffineIndependent ℝ v) (k : Face) : grad v k ≠ 0 := by
  intro h
  have h1 (x : Point) : bary v k x = if k = 0 then 1 else 0 := by
    rw [bary, h, inner_zero_left, add_zero]
  have h2 := FourFacePaths.bary_vertex v hv k k
  have h3 := FourFacePaths.bary_vertex v hv k (k + 1)
  have h4 : k ≠ k + 1 := by
    have h5 : ∀ j : Face, j ≠ j + 1 := by decide
    exact h5 k
  rw [if_pos rfl, h1] at h2
  rw [if_neg h4, h1, h2] at h3
  exact one_ne_zero h3

/-- A barycentric coordinate along a translation. -/
theorem bary_add (k : Face) (x u : Point) : bary v k (x + u) = bary v k x + ⟪grad v k, u⟫ := by
  rw [bary, bary, show x + u - v 0 = (x - v 0) + u by abel, inner_add_right, add_assoc]

/-- An affine isometry that fixes the plane of a face and is not the identity is the reflection in
this plane. -/
theorem affine_eq_mirror (hv : AffineIndependent ℝ v) (k : Face) (F : Point ≃ᵃⁱ[ℝ] Point)
    (hfix : ∀ q, bary v k q = 0 → F q = q) (hne : ∃ x, F x ≠ x) (x : Point) :
    F x = x - (2 * bary v k x / ‖grad v k‖ ^ 2) • grad v k := by
  have hg := grad_ne_zero_of_independent hv k
  obtain ⟨n, hn⟩ : ∃ n, n = grad v k := ⟨_, rfl⟩
  rw [← hn]
  rw [← hn] at hg
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hfoot (y : Point) : bary v k (y - (bary v k y / ‖n‖ ^ 2) • n) = 0 := by
    rw [sub_eq_add_neg, ← neg_smul, bary_add, ← hn, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hmap (q u : Point) : F (q + u) = F q + F.linearIsometryEquiv u := by
    have h1 := F.map_vadd q u
    simp only [vadd_eq_add] at h1
    rw [add_comm q, h1, add_comm]
  obtain ⟨q, hq⟩ : ∃ q, bary v k q = 0 := ⟨_, hfoot 0⟩
  have hperp (u : Point) (hu : ⟪n, u⟫ = 0) : F.linearIsometryEquiv u = u := by
    have h1 := hfix (q + u) (by rw [bary_add, ← hn, hu, hq, add_zero])
    rw [hmap, hfix q hq] at h1
    exact add_left_cancel h1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⟪n, F.linearIsometryEquiv n⟫ / ‖n‖ ^ 2 := ⟨_, rfl⟩
  have himg : F.linearIsometryEquiv n = c • n := by
    obtain ⟨u, hu⟩ : ∃ u, u = F.linearIsometryEquiv n - c • n := ⟨_, rfl⟩
    have h1 : ⟪n, u⟫ = 0 := by
      rw [hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc,
        div_mul_cancel₀ _ hn2, sub_self]
    have h2 : ⟪F.linearIsometryEquiv n, u⟫ = 0 := by
      conv_lhs => rw [← hperp u h1]
      rw [LinearIsometryEquiv.inner_map_map, h1]
    have h3 : ⟪u, u⟫ = 0 := by
      have h4 : ⟪u, u⟫ = ⟪F.linearIsometryEquiv n - c • n, u⟫ := by rw [← hu]
      rw [h4, inner_sub_left, h2, real_inner_smul_left, h1, mul_zero, sub_zero]
    exact sub_eq_zero.mp (hu ▸ inner_self_eq_zero.mp h3)
  have hc2 : c = 1 ∨ c = -1 := by
    have h1 := F.linearIsometryEquiv.norm_map n
    rw [himg, norm_smul, Real.norm_eq_abs] at h1
    have h2 : |c| = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.mpr hg) (h1.trans (one_mul _).symm)
    exact eq_or_eq_neg_of_abs_eq h2
  have hF (y : Point) : F y = y + ((c - 1) * (bary v k y / ‖n‖ ^ 2)) • n := by
    have h1 := hmap (y - (bary v k y / ‖n‖ ^ 2) • n) ((bary v k y / ‖n‖ ^ 2) • n)
    rw [sub_add_cancel, hfix _ (hfoot y), map_smul, himg] at h1
    rw [h1]
    module
  have hc1 : c = -1 := by
    refine hc2.resolve_left fun h => ?_
    obtain ⟨y, hy⟩ := hne
    exact hy (by rw [hF, h, sub_self, zero_mul, zero_smul, add_zero])
  rw [hF, hc1]
  module

/-- The mirror of a face fixes the points of the face plane. -/
theorem faceReflect_of_bary_eq_zero (hv : AffineIndependent ℝ v) (k : Face) {q : Point}
    (hq : bary v k q = 0) : faceReflect v k q = q := by
  refine (EuclideanGeometry.reflection_eq_self_iff q).mpr ?_
  have h1 : k + 1 ≠ k := by
    have h5 : ∀ j : Face, j + 1 ≠ j := by decide
    exact h5 k
  have h2 := FourFacePaths.bary_vertex v hv k (k + 1)
  rw [if_neg h1.symm] at h2
  change q - v (k + 1) ∈ (Submodule.span ℝ {grad v k})ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h3 := bary_add (v := v) k (v (k + 1)) (q - v (k + 1))
  rw [add_sub_cancel, hq, h2, zero_add] at h3
  exact h3.symm

/-- The formula of the mirror of a face. -/
theorem faceReflect_formula (hv : AffineIndependent ℝ v) (k : Face) (x : Point) :
    faceReflect v k x = x - (2 * bary v k x / ‖grad v k‖ ^ 2) • grad v k := by
  refine affine_eq_mirror hv k _ (fun q hq => faceReflect_of_bary_eq_zero hv k hq)
    ⟨v k, fun h => ?_⟩ x
  have h1 := (EuclideanGeometry.reflection_eq_self_iff (s := facePlane v k) (v k)).mp h
  change v k - v (k + 1) ∈ (Submodule.span ℝ {grad v k})ᗮ at h1
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
  have h2 : k + 1 ≠ k := by
    have h5 : ∀ j : Face, j + 1 ≠ j := by decide
    exact h5 k
  have h3 := bary_add (v := v) k (v (k + 1)) (v k - v (k + 1))
  rw [add_sub_cancel, h1, add_zero, FourFacePaths.bary_vertex v hv, FourFacePaths.bary_vertex v hv, if_pos rfl,
    if_neg h2.symm] at h3
  exact one_ne_zero h3

/-- The mirror of a face changes the sign of its barycentric coordinate. -/
theorem bary_faceReflect (hv : AffineIndependent ℝ v) (k : Face) (x : Point) :
    bary v k (faceReflect v k x) = -bary v k x := by
  have hg := norm_ne_zero_iff.mpr (grad_ne_zero_of_independent hv k)
  rw [faceReflect_formula hv, sub_eq_add_neg, ← neg_smul, bary_add, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The mirror of a face is an involution. -/
theorem faceReflect_faceReflect (k : Face) (x : Point) :
    faceReflect v k (faceReflect v k x) = x :=
  EuclideanGeometry.reflection_reflection _ x

private theorem quadratic_zero {a b c : Point} {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (h1 : a + t₁ • b + t₁ ^ 2 • c = 0) (h2 : a + t₂ • b + t₂ ^ 2 • c = 0)
    (h3 : a + t₃ • b + t₃ ^ 2 • c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e (s t : ℝ) (hst : s ≠ t) (hs : a + s • b + s ^ 2 • c = 0)
      (ht : a + t • b + t ^ 2 • c = 0) : b + (s + t) • c = 0 := by
    have h : (s - t) • (b + (s + t) • c) = 0 := by
      have h' := congrArg₂ (· - ·) hs ht
      simp only [sub_self] at h'
      rw [← h']
      module
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hst)
  have e1 := e t₁ t₂ h12 h1 h2
  have e2 := e t₁ t₃ h13 h1 h3
  have hc : c = 0 := by
    have h : (t₂ - t₃) • c = 0 := by
      have h' := congrArg₂ (· - ·) e1 e2
      simp only [sub_self] at h'
      rw [← h']
      module
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
  have hb : b = 0 := by rwa [hc, smul_zero, add_zero] at e1
  rw [hb, hc, smul_zero, smul_zero, add_zero, add_zero] at h1
  exact ⟨h1, hb, hc⟩

/-- **The mirror of an open face belongs to every model that describes the tetrahedron near a
point of the face.** Its sign is `-1`. -/
theorem exists_mirror_element (hv : AffineIndependent ℝ v) {I : ImageGroup} {U : Opens Point}
    (hI : IsChamber I U) (e : Point ≃ᵃⁱ[ℝ] Point) {O : Set Point} (hO : IsOpen O)
    (agree : (tetrahedronInterior v : Set Point) ∩ O = e ⁻¹' I.chamber ∩ O) {k : Face} {p : Point}
    (hpO : p ∈ O) (hp : bary v k p = 0) (hpk : p ∈ offFaces v {k}) :
    ∃ g : I.Element, I.sign g = -1 ∧ imageMotion I e g = faceReflect v k := by
  have hg := grad_ne_zero_of_independent hv k
  -- points of the face plane near `p` are on the boundary of the chamber
  have hW : IsOpen (O ∩ offFaces v {k}) := hO.inter (isOpen_offFaces _)
  have hmirror : ∀ q ∈ O ∩ offFaces v {k}, bary v k q = 0 →
      ∃ g, I.sign g = -1 ∧ imageMotion I e g q = q := by
    intro q hq hq0
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, q + t • grad v k ∈ O ∩ offFaces v {k} := by
      have hc : Continuous fun t : ℝ => q + t • grad v k := by fun_prop
      refine hc.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)
      simpa using hq
    have hb (t : ℝ) : bary v k (q + t • grad v k) = t * ‖grad v k‖ ^ 2 := by
      rw [bary_add, hq0, real_inner_smul_right, real_inner_self_eq_norm_sq, zero_add]
    have hn2 : 0 < ‖grad v k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
    have hmem (t : ℝ) (ht : q + t • grad v k ∈ O ∩ offFaces v {k}) :
        e (q + t • grad v k) ∈ I.chamber ↔ 0 < t := by
      have h1 : q + t • grad v k ∈ tetrahedronInterior v ↔ 0 < t := by
        rw [mem_tetrahedronInterior_iff_bary hv]
        constructor
        · intro h
          have h2 := h k
          rw [hb] at h2
          exact pos_of_mul_pos_left h2 hn2.le
        · intro h i
          by_cases hi : i = k
          · rw [hi, hb]
            exact mul_pos h hn2
          · exact ht.2 i hi
      rw [← h1]
      constructor
      · intro h
        have h2 : q + t • grad v k ∈ e ⁻¹' I.chamber ∩ O := ⟨h, ht.1⟩
        rw [← agree] at h2
        exact h2.1
      · intro h
        have h2 : q + t • grad v k ∈ (tetrahedronInterior v : Set Point) ∩ O := ⟨h, ht.1⟩
        rw [agree] at h2
        exact h2.1
    have hcl : e q ∈ closure (U : Set Point) := by
      have h1 : Tendsto (fun t : ℝ => e (q + t • grad v k)) (𝓝[>] 0) (𝓝 (e q)) := by
        have hc : Continuous fun t : ℝ => e (q + t • grad v k) :=
          e.continuous.comp (by fun_prop)
        have h2 := hc.tendsto 0
        rw [zero_smul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h1 ?_
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
      rw [← hI.chamber]
      exact (hmem t ht).mpr htpos
    have hnot : e q ∉ (U : Set Point) := by
      intro h
      have hc : Continuous fun t : ℝ => e (q + t • grad v k) := e.continuous.comp (by fun_prop)
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, e (q + t • grad v k) ∈ (U : Set Point) :=
        hc.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by simpa using h))
      obtain ⟨t, ⟨h2, h3⟩, h4⟩ := (((h1.and hnear).filter_mono
        (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin).exists
      rw [← hI.chamber] at h2
      exact lt_asymm h4 ((hmem t h3).mp h2)
    obtain ⟨g, hg1, hg2⟩ := hI.mirror (e q) hcl hnot
    refine ⟨g, hg1, ?_⟩
    change e.symm (I.action g (e q)) = q
    rw [hg2, e.symm_apply_apply]
  -- a curve in the face plane
  have hdim : Module.finrank ℝ (Submodule.span ℝ {grad v k})ᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {grad v k})
    rw [finrank_span_singleton hg, finrank_euclideanSpace_fin] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ _ hdim
  obtain ⟨a, ha⟩ : ∃ a, a = (b 0 : Point) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (b 1 : Point) := ⟨_, rfl⟩
  have horth (u : (Submodule.span ℝ {grad v k})ᗮ) : ⟪grad v k, (u : Point)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
  have hplane (s t : ℝ) : bary v k (p + (s • a + t • c)) = 0 := by
    rw [bary_add, hp, inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hc,
      horth, horth, mul_zero, mul_zero, add_zero, add_zero]
  have hcurve : ∀ᶠ t : ℝ in 𝓝 0, p + (t • a + t ^ 2 • c) ∈ O ∩ offFaces v {k} := by
    have hcc : Continuous fun t : ℝ => p + (t • a + t ^ 2 • c) := by fun_prop
    refine hcc.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)
    simpa using And.intro hpO hpk
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hcurve
  have hchoose (t : Ioo (0 : ℝ) δ) : ∃ g, I.sign g = -1 ∧
      imageMotion I e g (p + ((t : ℝ) • a + (t : ℝ) ^ 2 • c)) =
        p + ((t : ℝ) • a + (t : ℝ) ^ 2 • c) := by
    refine hmirror _ (hball ?_) (hplane _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos t.2.1]
    exact t.2.2
  choose f hf using hchoose
  have : Infinite (Ioo (0 : ℝ) δ) := (Ioo_infinite hδ).to_subtype
  obtain ⟨g, hinf⟩ := Finite.exists_infinite_fiber f
  have hinf' : (f ⁻¹' {g}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨t₁, h1⟩ := hinf'.nonempty
  obtain ⟨t₂, h2, h12⟩ := hinf'.exists_notMem_finset {t₁}
  obtain ⟨t₃, h3, h123⟩ := hinf'.exists_notMem_finset {t₁, t₂}
  rw [Finset.mem_singleton] at h12
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h123
  obtain ⟨M, hM⟩ : ∃ M, M = imageMotion I e g := ⟨_, rfl⟩
  have hmap (q u : Point) : M (q + u) = M q + M.linearIsometryEquiv u := by
    have h4 := M.map_vadd q u
    simp only [vadd_eq_add] at h4
    rw [add_comm q, h4, add_comm]
  have hpoly (t : Ioo (0 : ℝ) δ) (ht : f t = g) : (M p - p) +
      (t : ℝ) • (M.linearIsometryEquiv a - a) +
      (t : ℝ) ^ 2 • (M.linearIsometryEquiv c - c) = 0 := by
    have h4 := (hf t).2
    rw [ht, ← hM, hmap, map_add, map_smul, map_smul] at h4
    rw [← sub_eq_zero] at h4
    rw [← h4]
    module
  obtain ⟨hp0, ha0, hc0⟩ := quadratic_zero (fun h => h12 (Subtype.ext h.symm))
    (fun h => h123.1 (Subtype.ext h.symm)) (fun h => h123.2 (Subtype.ext h.symm))
    (hpoly t₁ h1) (hpoly t₂ h2) (hpoly t₃ h3)
  have hsign : I.sign g = -1 := h1 ▸ (hf t₁).1
  have hfix (q : Point) (hq : bary v k q = 0) : M q = q := by
    have hmem : q - p ∈ (Submodule.span ℝ {grad v k})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h4 := bary_add (v := v) k p (q - p)
      rw [add_sub_cancel, hq, hp, zero_add] at h4
      exact h4.symm
    have h4 := congrArg (Subtype.val) (b.sum_repr ⟨q - p, hmem⟩)
    rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, ← ha,
      ← hc] at h4
    dsimp only at h4
    have h5 : q = p + (q - p) := by abel
    rw [h5, ← h4, hmap, map_add, map_smul, map_smul, sub_eq_zero.mp hp0, sub_eq_zero.mp ha0,
      sub_eq_zero.mp hc0]
  have hne : ∃ x, M x ≠ x := by
    by_contra hcon
    push Not at hcon
    have hone : I.action g = 1 := by
      refine LinearIsometryEquiv.ext fun y => ?_
      have h4 := hcon (e.symm y)
      rw [hM] at h4
      change e.symm (I.action g (e (e.symm y))) = e.symm y at h4
      rw [e.apply_symm_apply] at h4
      exact e.symm.injective h4
    obtain ⟨x, g₀, hx⟩ := hI.unique_image.exists
    have h4 : g₀ * g = g₀ := by
      refine (hx _).mp ?_
      rw [map_mul, hone, mul_one]
      exact (hx g₀).mpr rfl
    have h5 : g = 1 := mul_left_cancel (h4.trans (mul_one g₀).symm)
    rw [h5, map_one] at hsign
    exact absurd hsign (by decide)
  refine ⟨g, hsign, AffineIsometryEquiv.ext fun x => ?_⟩
  rw [← hM, affine_eq_mirror hv k M hfix hne, faceReflect_formula hv]

variable {m : ℕ}

private theorem shifted_bound (k t : ℝ) :
    ((1 + (k - t) ^ 2) ^ 3)⁻¹ ≤ (2 * (1 + k ^ 2)) ^ 3 * ((1 + t ^ 2) ^ 3)⁻¹ := by
  have h : 1 + t ^ 2 ≤ 2 * (1 + k ^ 2) * (1 + (k - t) ^ 2) := by
    nlinarith [sq_nonneg (2 * k - t), sq_nonneg (k * (k - t)), sq_nonneg k, sq_nonneg (k - t)]
  have h1 : (1 + t ^ 2) ^ 3 ≤ (2 * (1 + k ^ 2)) ^ 3 * (1 + (k - t) ^ 2) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h1

/-- The integrand of a chain in the coordinates of the models. -/
private def modelTerm (I : Fin (m + 1) → ImageGroup) (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (w : MarkedPoint m → ℂ) (k : ℝ) (γ : ∀ j, (I j).Element)
    (p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point)) : ℂ :=
  (∏ j, (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
      planeWave (p.1 j) ((I j).action (γ j) (e j (p.2 (j + 1))) - e j (p.2 j))) *
    delayTransform w (fun j => k - ‖p.1 j‖) p.2

private theorem integrable_modelTerm (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ} (hw : JointTest w) (k : ℝ)
    (γ : ∀ j, (I j).Element) : Integrable (modelTerm I e w k γ) := by
  obtain ⟨C, hC, hb⟩ := delayTransform_decay hw 3
  obtain ⟨R, _, hR⟩ := hw.exists_box
  have hbox : volume (positionBox m R) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Point) R).measure_lt_top.ne
  have hboxm : MeasurableSet (positionBox m R) :=
    MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hshift : Integrable fun ξ : Point => ((1 + (k - ‖ξ‖) ^ 2) ^ 3)⁻¹ := by
    refine (integrable_sixth_decay.const_mul ((2 * (1 + k ^ 2)) ^ 3)).mono'
      (Continuous.inv₀ (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
      (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact shifted_bound k ‖ξ‖
  have h1 : Integrable fun ξ : Fin (m + 1) → Point =>
      ∏ j, ((1 + (k - ‖ξ j‖) ^ 2) ^ 3)⁻¹ :=
    Integrable.fintype_prod fun _ : Fin (m + 1) => hshift
  have h2 : Integrable ((positionBox m R).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hboxm).mpr (integrableOn_const hbox)
  have h3 := (h1.mul_prod h2).const_mul
    (C * ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖ ^ (m + 1))
  refine h3.mono' ?_ (.of_forall fun p => ?_)
  · have hd : Continuous fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        delayTransform w (fun j => k - ‖p.1 j‖) p.2 :=
      (continuous_delayTransform hw).comp
        (f := fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
          ((fun j => k - ‖p.1 j‖), p.2)) (by fun_prop)
    refine Continuous.aestronglyMeasurable ?_
    refine (continuous_finsetProd _ fun j _ => continuous_const.mul ?_).mul hd
    have h4 : Continuous fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
        (I j).action (γ j) (e j (p.2 (j + 1))) - e j (p.2 j) := by
      have h5 (i : Fin (m + 1)) : Continuous
          fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => e j (p.2 i) :=
        (e j).continuous.comp ((continuous_apply i).comp continuous_snd)
      exact (((I j).action (γ j)).continuous.comp (h5 _)).sub (h5 j)
    have h6 : Continuous fun p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) => p.1 j :=
      (continuous_apply j).comp continuous_fst
    unfold planeWave
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (h6.inner h4)))
  · by_cases hx : p.2 ∈ positionBox m R
    · have h4 (j : Fin (m + 1)) : ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
          planeWave (p.1 j) ((I j).action (γ j) (e j (p.2 (j + 1))) - e j (p.2 j))‖ =
          ‖(((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹‖ := by
        rw [norm_mul, planeWave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [indicator_of_mem hx, mul_one, modelTerm, norm_mul, norm_prod]
      simp only [h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_left (hb _ p.2) (by positivity)).trans (le_of_eq ?_)
      ring
    · rw [indicator_of_notMem hx, mul_zero, mul_zero, modelTerm,
        delayTransform_eq_zero hR _ hx, mul_zero, norm_zero]

/-- **A chain with marks on the faces.** In the marks of `A` the weight is even under an isometry
that belongs, with sign `-1`, to both neighbouring groups, and the chambers cut these marks to a
half space which the isometry exchanges with its complement. If no choice of group elements
unfolds a tuple in the support of the weight, the trace of the chain decays rapidly. -/
theorem rapidDecay_mirrorChain (hm : 1 ≤ m) (I : Fin (m + 1) → ImageGroup)
    (e : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point) {w : MarkedPoint m → ℂ} (hw : JointTest w)
    (A : Finset (Fin (m + 1))) (σ : Fin (m + 1) → Point ≃ᵃⁱ[ℝ] Point)
    (H : Fin (m + 1) → Set Point) (hH : ∀ l ∈ A, MeasurableSet (H l))
    (hinv : ∀ l ∈ A, ∀ x, σ l (σ l x) = x)
    (hswap : ∀ l ∈ A, ∀ᵐ x : Point, (σ l x ∈ H l ↔ x ∉ H l))
    (hout : ∀ l ∈ A, ∃ g : (I l).Element, (I l).sign g = -1 ∧ imageMotion (I l) (e l) g = σ l)
    (hin : ∀ l ∈ A, ∀ p, p + 1 = l →
      ∃ g : (I p).Element, (I p).sign g = -1 ∧ imageMotion (I p) (e p) g = σ l)
    (heven : ∀ l ∈ A, ∀ z : MarkedPoint m, w (update z.1 l (σ l (z.1 l)), z.2) = w z)
    (hcut : ∀ z, w z ≠ 0 → chamberCut I e z.1 = ∏ l ∈ A, (H l).indicator 1 (z.1 l))
    (hno : ∀ γ, ∀ z ∈ tsupport w, ∀ ν, ¬ UnfoldsAlong (chainMotion I e γ) ν z) :
    RapidDecay (chainTrace (fun j => placedGap (I j) (e j)) w) := by
  classical
  have key : ∀ k : ℝ, chainTrace (fun j => placedGap (I j) (e j)) w k =
      ((1 : ℂ) / 2) ^ A.card * ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) w k := by
    intro k
    let cut (S : Finset (Fin (m + 1))) (x : Fin (m + 1) → Point) : ℂ :=
      ∏ l ∈ S, (H l).indicator 1 (x l)
    let J (S : Finset (Fin (m + 1))) (γ : ∀ j, (I j).Element) : ℂ :=
      ∫ p : (Fin (m + 1) → Point) × (Fin (m + 1) → Point),
        cut S p.2 * modelTerm I e w k γ p
    have hcutm (S) (hS : S ⊆ A) : Measurable (cut S) :=
      Finset.measurable_prod _ fun l hl =>
        (measurable_one.indicator (hH l (hS hl))).comp (measurable_pi_apply l)
    have hcutb (S) (x) : ‖cut S x‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ =>
        (norm_indicator_le_norm_self _ _).trans (by simp)
    have hint (S) (hS : S ⊆ A) (γ) : Integrable fun p => cut S p.2 * modelTerm I e w k γ p :=
      (integrable_modelTerm I e hw k γ).bdd_mul (c := 1)
        ((hcutm S hS).comp measurable_snd).aestronglyMeasurable
        (.of_forall fun p => hcutb S p.2)
    have hstep (a) (haA : a ∈ A) (S) (hS : S ⊆ A) (haS : a ∉ S) :
        ∑ γ, chainSign I γ * J (insert a S) γ =
          (1 / 2 : ℂ) * ∑ γ, chainSign I γ * J S γ := by
      obtain ⟨p, hp⟩ : ∃ p : Fin (m + 1), p + 1 = a := ⟨a - 1, sub_add_cancel a 1⟩
      have hpa : p ≠ a := fun h => by
        rw [h] at hp
        have h1 : (1 : Fin (m + 1)) = 0 := by rwa [add_eq_left] at hp
        rw [Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1
        exact one_ne_zero h1
      obtain ⟨s, hs1, hs2⟩ := hout a haA
      obtain ⟨t, ht1, ht2⟩ := hin a haA p hp
      have hsm (x : Point) : (I a).action s (e a x) = e a (σ a x) := by
        rw [← hs2]
        exact ((e a).apply_symm_apply _).symm
      have htm (x : Point) : (I p).action t (e p x) = e p (σ a x) := by
        rw [← ht2]
        exact ((e p).apply_symm_apply _).symm
      -- the reflection of the mark `a`
      let F (j : Fin (m + 1)) : Point → Point := if j = a then σ a else id
      let R (x : Fin (m + 1) → Point) : Fin (m + 1) → Point := fun j => F j (x j)
      have hRa (x) : R x a = σ a (x a) := by simp [R, F]
      have hRne (x) (j) (hj : j ≠ a) : R x j = x j := by simp [R, F, hj]
      have hRu (x) : R x = update x a (σ a (x a)) := by
        funext j
        by_cases hj : j = a
        · subst hj
          rw [update_self, hRa]
        · rw [update_of_ne hj, hRne x j hj]
      have hRR (x) : R (R x) = x := by
        funext j
        by_cases hj : j = a
        · subst hj
          rw [hRa, hRa, hinv _ haA]
        · rw [hRne _ j hj, hRne _ j hj]
      have hFm (j) : MeasurePreserving (F j) volume volume := by
        simp only [F]
        split_ifs
        · exact measurePreserving_affine (σ a)
        · exact MeasurePreserving.id _
      have hRm : MeasurePreserving R volume volume := volume_preserving_pi hFm
      have hRc : Continuous R := continuous_pi fun j => by
        have h1 : Continuous (F j) := by
          simp only [F]
          split_ifs
          · exact (σ a).continuous
          · exact continuous_id
        exact h1.comp (continuous_apply j)
      let Re : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
        { toFun := R, invFun := R, left_inv := hRR, right_inv := hRR,
          measurable_toFun := hRc.measurable, measurable_invFun := hRc.measurable }
      -- the rotation of the frequency of the gap `a`
      let Q (j : Fin (m + 1)) : Point ≃ₗᵢ[ℝ] Point :=
        if j = a then (I a).action s⁻¹ else LinearIsometryEquiv.refl ℝ Point
      let T : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
        MeasurableEquiv.piCongrRight fun j => (Q j).toHomeomorph.toMeasurableEquiv
      have hTm : MeasurePreserving T volume volume :=
        volume_preserving_pi fun j => (Q j).measurePreserving
      have hTa (ξ : Fin (m + 1) → Point) (j) : T ξ j = Q j (ξ j) := rfl
      let E : (∀ j, (I j).Element) → ∀ j, (I j).Element := fun γ =>
        update (update γ a (s⁻¹ * γ a)) p (γ p * t)
      have hEa (γ) : E γ a = s⁻¹ * γ a := by
        simp only [E]
        rw [update_of_ne hpa.symm, update_self]
      have hEp (γ) : E γ p = γ p * t := update_self _ _ _
      have hEne (γ) (j) (hj : j ≠ a) (hj' : j ≠ p) : E γ j = γ j := by
        simp only [E]
        rw [update_of_ne hj', update_of_ne hj]
      have hEbij : Bijective E := by
        refine Finite.injective_iff_bijective.mp fun γ γ' h => funext fun j => ?_
        have hj := congrFun h j
        by_cases h1 : j = a
        · subst h1
          rw [hEa, hEa] at hj
          exact mul_left_cancel hj
        by_cases h2 : j = p
        · subst h2
          rw [hEp, hEp] at hj
          exact mul_right_cancel hj
        rwa [hEne γ j h1 h2, hEne γ' j h1 h2] at hj
      have hsign (γ) : chainSign I (E γ) = chainSign I γ := by
        have h1 (j) : (I j).sign (E γ j) =
            (I j).sign (γ j) * ((if j = a then -1 else 1) * (if j = p then -1 else 1)) := by
          by_cases h1 : j = a
          · subst h1
            rw [hEa, map_mul, map_inv, hs1, if_pos rfl, if_neg hpa.symm, inv_neg_one, mul_one,
              mul_comm]
          by_cases h2 : j = p
          · subst h2
            rw [hEp, map_mul, ht1, if_neg h1, if_pos rfl, one_mul]
          rw [hEne γ j h1 h2, if_neg h1, if_neg h2, one_mul, mul_one]
        have h2 : ∏ j, (I j).sign (E γ j) = ∏ j, (I j).sign (γ j) := by
          simp only [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
          rw [neg_one_mul, neg_neg, mul_one]
        have h3 (γ' : ∀ j, (I j).Element) : chainSign I γ' =
            (((∏ j, (I j).sign (γ' j) : ℤˣ) : ℤ) : ℂ) := by
          rw [chainSign, Units.coe_prod, Int.cast_prod]
        rw [h3, h3, h2]
      have hwR (x) (l : Fin (m + 1) → ℝ) : delayTransform w l (R x) = delayTransform w l x := by
        simp only [delayTransform]
        congr 1
        funext s'
        rw [hRu, heven a haA (x, s')]
      have hterm (γ) (ξ x : Fin (m + 1) → Point) :
          modelTerm I e w k γ (ξ, R x) = modelTerm I e w k (E γ) (T ξ, x) := by
        have hn : (fun j => k - ‖T ξ j‖) = fun j => k - ‖ξ j‖ := by
          funext j
          rw [hTa, LinearIsometryEquiv.norm_map]
        rw [modelTerm, modelTerm]
        dsimp only
        rw [hn, hwR]
        congr 1
        refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
        by_cases h1 : j = a
        · subst h1
          have h2 : j + 1 ≠ j := fun h => by
            exact hpa (add_right_cancel (hp.trans h.symm))
          have h4 : (I j).action (γ j) (e j (R x (j + 1))) - e j (R x j) =
              (I j).action s ((I j).action (E γ j) (e j (x (j + 1))) - e j (x j)) := by
            rw [hRa, hRne x _ h2, ← hsm, map_sub, hEa, map_mul]
            congr 1
            change _ = (I j).action s ((I j).action s⁻¹ _)
            rw [map_inv]
            exact ((I j).action s).apply_symm_apply _ |>.symm
          have h5 : T ξ j = ((I j).action s).symm (ξ j) := by
            rw [hTa]
            simp only [Q, if_pos]
            rw [map_inv]
            rfl
          rw [h4, h5, planeWave, planeWave]
          congr 3
          have h6 := ((I j).action s).inner_map_map (((I j).action s).symm (ξ j))
            ((I j).action (E γ j) (e j (x (j + 1))) - e j (x j))
          rwa [((I j).action s).apply_symm_apply] at h6
        have h3 : T ξ j = ξ j := by
          rw [hTa]
          simp only [Q, if_neg h1]
          rfl
        by_cases h2 : j = p
        · subst h2
          rw [h3, hp, hRa, hRne x j h1, hEp, ← htm, map_mul]
          rfl
        have h4 : j + 1 ≠ a := fun h => h2 (add_right_cancel (h.trans hp.symm))
        rw [h3, hRne x j h1, hRne x _ h4, hEne γ j h1 h2]
      have hcutR (x) : cut S (R x) = cut S x :=
        Finset.prod_congr rfl fun l hl => by rw [hRne x l (ne_of_mem_of_not_mem hl haS)]
      -- the two halves have the same sum
      let K (χ : (Fin (m + 1) → Point) → ℂ) (γ : ∀ j, (I j).Element) : ℂ :=
        ∫ q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point), χ q.2 * modelTerm I e w k γ q
      have hchange (χ : (Fin (m + 1) → Point) → ℂ) (γ) :
          K (fun x => χ (R x)) γ = K χ (E γ) := by
        have h1 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) Re)
            (volume : Measure ((Fin (m + 1) → Point) × (Fin (m + 1) → Point))) volume :=
          (MeasurePreserving.id volume).prod hRm
        have h2 : MeasurePreserving (MeasurableEquiv.prodCongr T (MeasurableEquiv.refl _))
            (volume : Measure ((Fin (m + 1) → Point) × (Fin (m + 1) → Point))) volume :=
          hTm.prod (MeasurePreserving.id volume)
        calc K (fun x => χ (R x)) γ
            = ∫ q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point),
              χ (R (R q.2)) * modelTerm I e w k γ (q.1, R q.2) :=
              (h1.integral_comp' fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
                χ (R q.2) * modelTerm I e w k γ q).symm
          _ = ∫ q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point),
              χ q.2 * modelTerm I e w k (E γ) (T q.1, q.2) := by
              simp only [hRR, hterm]
          _ = K χ (E γ) :=
              h2.integral_comp' fun q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point) =>
                χ q.2 * modelTerm I e w k (E γ) q
      have hhalf : ∀ᵐ q : (Fin (m + 1) → Point) × (Fin (m + 1) → Point),
          (H a).indicator (1 : Point → ℂ) (R q.2 a) = 1 - (H a).indicator 1 (q.2 a) := by
        have h1 : ∀ᵐ x : Fin (m + 1) → Point, (σ a (x a) ∈ H a ↔ x a ∉ H a) :=
          (Measure.quasiMeasurePreserving_eval (fun _ => (volume : Measure Point)) a).ae
            (hswap a haA)
        refine (Measure.quasiMeasurePreserving_snd.ae h1).mono fun q hq => ?_
        rw [hRa]
        by_cases h2 : q.2 a ∈ H a
        · rw [indicator_of_mem h2, indicator_of_notMem (fun h => hq.mp h h2), Pi.one_apply,
            sub_self]
        · rw [indicator_of_notMem h2, indicator_of_mem (hq.mpr h2), Pi.one_apply, sub_zero]
      have hsum (γ) : K (fun x => cut (insert a S) (R x)) γ = J S γ - J (insert a S) γ := by
        have h1 := integral_sub (hint S hS γ)
          (hint (insert a S) (Finset.insert_subset haA hS) γ)
        refine Eq.trans (integral_congr_ae (hhalf.mono fun q hq => ?_)) h1
        have h2 (x) : cut (insert a S) x = (H a).indicator 1 (x a) * cut S x :=
          Finset.prod_insert haS
        simp only [h2, hq, hcutR]
        ring
      have h1 : ∑ γ, chainSign I γ * K (fun x => cut (insert a S) (R x)) γ =
          ∑ γ, chainSign I γ * J (insert a S) γ := by
        refine Fintype.sum_bijective E hEbij _ _ fun γ => ?_
        rw [hchange (cut (insert a S)), hsign]
      simp only [hsum, mul_sub, Finset.sum_sub_distrib] at h1
      linear_combination (-1 / 2 : ℂ) * h1
    have hall (S) (hS : S ⊆ A) : ∑ γ, chainSign I γ * J S γ =
        ((1 : ℂ) / 2) ^ S.card * ∑ γ, chainSign I γ * J ∅ γ := by
      induction S using Finset.induction_on with
      | empty => rw [Finset.card_empty, pow_zero, one_mul]
      | insert a S haS ih =>
        have hS' := (Finset.subset_insert a S).trans hS
        rw [hstep a (hS (Finset.mem_insert_self _ _)) S hS' haS, ih hS',
          Finset.card_insert_of_notMem haS, pow_succ]
        ring
    have hunf (γ) : unfoldedTrace I e γ w k = (1 / (2 * Real.pi) : ℂ) * J A γ := by
      rw [unfoldedTrace]
      congr 1
      refine Eq.trans ?_ (integral_prod _ (hint A subset_rfl γ)).symm
      refine integral_congr_ae (.of_forall fun ξ => integral_congr_ae (.of_forall fun x => ?_))
      change chamberCut I e x * _ * _ = cut A x * (_ * _)
      rw [mul_assoc]
      by_cases hx : ∃ s, w (x, s) ≠ 0
      · obtain ⟨s, hs⟩ := hx
        rw [hcut _ hs]
      · push Not at hx
        have h3 : delayTransform w (fun j => k - ‖ξ j‖) x = 0 := by
          rw [delayTransform]
          simp only [hx, zero_mul, integral_zero]
        rw [h3, mul_zero, mul_zero, mul_zero]
    have hfree (γ) : freeChain (chainMotion I e γ) w k = (1 / (2 * Real.pi) : ℂ) * J ∅ γ := by
      let L (j : Fin (m + 1)) : Point ≃ₗᵢ[ℝ] Point := (e j).linearIsometryEquiv
      let T : (Fin (m + 1) → Point) ≃ᵐ (Fin (m + 1) → Point) :=
        MeasurableEquiv.piCongrRight fun j => (L j).toHomeomorph.toMeasurableEquiv
      have hT : MeasurePreserving T volume volume :=
        volume_preserving_pi fun j => (L j).measurePreserving
      have hTa (ξ : Fin (m + 1) → Point) (j) : T ξ j = L j (ξ j) := rfl
      have hJ : J ∅ γ = ∫ ξ, ∫ x, modelTerm I e w k γ (ξ, x) := by
        have h1 : J ∅ γ = ∫ p, modelTerm I e w k γ p := by
          simp only [J, cut, Finset.prod_empty, one_mul]
        rw [h1]
        exact integral_prod _ (integrable_modelTerm I e hw k γ)
      rw [freeChain, hJ]
      congr 1
      refine Eq.trans ?_ (hT.integral_comp' fun ξ => ∫ x, modelTerm I e w k γ (ξ, x))
      refine integral_congr_ae (.of_forall fun ξ => integral_congr_ae (.of_forall fun x => ?_))
      have h1 (j : Fin (m + 1)) :
          planeWave (T ξ j) ((I j).action (γ j) (e j (x (j + 1))) - e j (x j)) =
            planeWave (ξ j) (gapVector (chainMotion I e γ) x j) := by
        have hsub (G : Point ≃ᵃⁱ[ℝ] Point) (a b : Point) :
            G.linearIsometryEquiv (a - b) = G a - G b := by
          exact G.map_vsub a b
        have h2 : (I j).action (γ j) (e j (x (j + 1))) - e j (x j) =
            L j (gapVector (chainMotion I e γ) x j) := by
          simp only [L, gapVector, hsub, chainMotion, imageMotion]
          congr 1
          exact ((e j).apply_symm_apply _).symm
        rw [h2, hTa, planeWave, planeWave, LinearIsometryEquiv.inner_map_map]
      have h2 : (fun j => k - ‖T ξ j‖) = fun j => k - ‖ξ j‖ := by
        funext j
        rw [hTa, LinearIsometryEquiv.norm_map]
      change _ = (∏ j, _ * planeWave (T ξ j) _) * delayTransform w (fun j => k - ‖T ξ j‖) x
      simp only [h1, h2]
    rw [groupTrace_eq_unfolded I e hw k]
    simp only [hunf, hfree]
    have h1 := hall A subset_rfl
    have h2 (c : (∀ j, (I j).Element) → ℂ) :
        ∑ γ, chainSign I γ * ((1 / (2 * Real.pi) : ℂ) * c γ) =
          (1 / (2 * Real.pi) : ℂ) * ∑ γ, chainSign I γ * c γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [h2, h2, h1]
    ring
  have h1 : RapidDecay fun k => ∑ γ, chainSign I γ * freeChain (chainMotion I e γ) w k :=
    RapidDecay.sum _ fun γ _ => rapidDecay_const_mul _ (rapidDecay_freeChain _ hw (hno γ))
  exact rapidDecay_of_eq (rapidDecay_const_mul (((1 : ℂ) / 2) ^ A.card) h1) fun k => (key k).symm

end HearingTetrahedra.Wave.ImageEvaluation
