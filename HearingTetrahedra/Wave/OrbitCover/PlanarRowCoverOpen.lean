import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverRigid
import HearingTetrahedra.Wave.OrbitCover.PlanarCoverEveryMember
import HearingTetrahedra.Wave.OrbitCover.TwoMirrorNeighbour
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedReverse
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedCompressed

/-!
# Periodic rays near the planar contact triangle

A periodic ray close to a ray along the planar contact triangle meets the active edge near the
marked point and each mirror face near the other corners. By the rigidity of the unfolded chord
it visits the three corners in the same order.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

namespace PlanarLoop

variable {v : Face → Point} {a b c d : Face} {X P Q : Point} {L : ℝ}
  (H : PlanarLoop v a b c d X P Q L)

include H

/-- Rays close to a ray with a right-angle corner on an edge of the carrier face
touch the mirror face near that corner. -/
theorem eventually_mirror {y : Path} {m n : Face} (hmn : ⟪grad v a, grad v m⟫ = 0)
    (cases4 : ∀ f : Face, f = a ∨ f = m ∨ f = n ∨ f = b)
    {t δ : ℝ} (hδ : 0 < δ) (mid : bary v m (y t) = 0)
    (before : 0 < bary v m (y (t - δ))) (after : 0 ≤ bary v m (y (t + δ)))
    (offn : ∀ s ∈ Icc (-δ) δ, 0 < bary v n (y (s + t)) ∧ 0 < bary v b (y (s + t))) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → ∃ s ∈ Icc (-δ) δ, bary v m (z (s + t)) = 0 := by
  have _ := H
  have shiftTendsto : Tendsto (fun z : Path => shiftPath z t) (𝓝 y) (𝓝 (shiftPath y t)) :=
    (continuous_shiftPath_apply t).tendsto y
  have corner : ⟪shiftPath y t δ + shiftPath y t (-δ) - (2 : ℝ) • shiftPath y t 0,
      grad v m⟫ ≠ 0 := by
    have e : ⟪shiftPath y t δ + shiftPath y t (-δ) - (2 : ℝ) • shiftPath y t 0, grad v m⟫ =
        bary v m (y (t + δ)) + bary v m (y (t - δ)) := by
      change ⟪y (δ + t) + y (-δ + t) - (2 : ℝ) • y (0 + t), grad v m⟫ = _
      rw [zero_add, add_comm δ t, show -δ + t = t - δ by ring, two_smul, real_inner_comm,
        add_sub_add_comm, inner_add_right, ← bary_sub, ← bary_sub, mid, sub_zero, sub_zero]
    rw [e]
    linarith
  have touch := shiftTendsto.eventually (eventually_touches (v := v) (shiftPath y t)
    (I := {a}) (w := grad v m) (by rintro f rfl; exact hmn) hδ corner)
  have openn : IsOpen {x : Point | 0 < bary v n x ∧ 0 < bary v b x} :=
    (isOpen_lt continuous_const (continuous_bary n)).inter
      (isOpen_lt continuous_const (continuous_bary b))
  have ev := ContinuousMap.eventually_mapsTo (f := shiftPath y t) isCompact_Icc openn offn
  filter_upwards [touch, shiftTendsto.eventually ev] with z h1 h2 hz
  obtain ⟨Γ, hΓ, -, hs⟩ := periodicRay_shiftPath hz t
  have h3 := h1 Γ hΓ hs
  push Not at h3
  obtain ⟨s, hsI, h4⟩ := h3
  have h5 : ¬ ∀ f ∉ ({a} : Set Face), 0 < bary v f (z (s + t)) := h4
  push Not at h5
  obtain ⟨f, hf, h6⟩ := h5
  have inside : Inside v (z (s + t)) := by
    rw [show z (s + t) = shiftPath z t s from rfl, ← hs, ← lift_space]
    exact (lift (Γ s)).property.1
  have h7 := h2 hsI
  refine ⟨s, hsI, ?_⟩
  rcases cases4 f with rfl | rfl | rfl | rfl
  · exact absurd rfl hf
  · exact le_antisymm h6 (inside f)
  · exact absurd h7.1 (not_lt.mpr h6)
  · exact absurd h7.2 (not_lt.mpr h6)

/-- Rays close to a ray which turns at the marked point meet the active edge near
that point. -/
theorem eventually_active {y : Path} (hy : y ∈ rays v L) {δ : ℝ} (hδ : 0 < δ) (eX : y 0 = X)
    (yplus : y δ - X = δ • unitFlight X P) (yminus : y (-δ) - X = (-δ) • unitFlight Q X)
    (other : ∀ u ∈ Icc (-δ) δ, ∀ m : Face, m ≠ a → m ≠ b → 0 < bary v m (y u))
    (bplus : 0 < bary v b (y δ)) (bminus : 0 < bary v b (y (-δ)))
    (aplus : bary v a (y δ) = 0) (aminus : bary v a (y (-δ)) = 0) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L →
      ∃ t ∈ Icc (-δ) δ, bary v a (z t) = 0 ∧ bary v b (z t) = 0 := by
  have hv := H.independent
  have dm : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have md : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  obtain ⟨D, hf, hν, hgi, hgj, ni, nj, hα, haa, hbb, hab, hae, hbe, hee⟩ :=
    exists_edgeWedge hv H.four.ab H.X_a H.X_b
  have inside (u : ℝ) : Inside v (y u) := by
    obtain ⟨Γ, -, -, hs⟩ := hy
    rw [← hs, ← lift_space]
    exact (lift (Γ u)).property.1
  have eea : ⟪D.e, grad v a⟫ = 0 := by
    rw [hgi, real_inner_smul_right, real_inner_comm D.b, hbe, mul_zero]
  have eeb : ⟪D.e, grad v b⟫ = 0 := by
    rw [hgj, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm D.a, real_inner_comm D.b, hae, hbe]
    ring
  have along : ⟪D.e, unitFlight Q X⟫ = ⟪D.e, unitFlight X P⟫ :=
    H.turn_X D.e (by rw [real_inner_comm, eea]) (by rw [real_inner_comm, eeb])
  have dsq (x u : Point) (r : ℝ) (h : x - X = r • u) (n : ‖u‖ = 1) :
      D.distSq x = r ^ 2 * (1 - ⟪D.e, u⟫ ^ 2) := by
    have h' := D.norm_sq (x - X)
    have : D.distSq x = ‖x - X‖ ^ 2 - ⟪x - X, D.e⟫ ^ 2 := by
      rw [EdgeWedge.distSq, hf, h']
      ring
    rw [this, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, n, real_inner_smul_left,
      real_inner_comm u]
    ring
  have eqd : D.distSq (y (-δ)) = D.distSq (y δ) := by
    rw [dsq _ _ _ yminus (norm_unitFlight H.QX), dsq _ _ _ yplus (norm_unitFlight H.XP), along]
    ring
  have qpos : 0 < D.distSq (y δ) := by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h => ?_
    have h' := h.symm
    rw [EdgeWedge.distSq, hf] at h'
    have z1 : ⟪y δ - X, D.a⟫ = 0 := by
      have := sq_nonneg ⟪y δ - X, D.b⟫
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have z2 : ⟪y δ - X, D.b⟫ = 0 := by
      have := sq_nonneg ⟪y δ - X, D.a⟫
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hb0 : bary v b (y δ) - bary v b X = 0 := by
      rw [bary_sub, hgj, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (y δ - X) D.a, real_inner_comm (y δ - X) D.b,
        z1, z2]
      ring
    rw [H.X_b, sub_zero] at hb0
    exact bplus.ne' hb0
  have azimuth (x : Point) (hxa : bary v a x = 0) (hxb : 0 < bary v b x) : D.cosine x = 1 := by
    have z2 : ⟪x - X, D.b⟫ = 0 := by
      have h : ⟪grad v a, x - X⟫ = 0 := by rw [← bary_sub, hxa, H.X_a, sub_self]
      rw [hgi, real_inner_smul_left, real_inner_comm (x - X) D.b] at h
      exact (mul_eq_zero.mp h).resolve_left ni.ne'
    have z1 : 0 < ⟪x - X, D.a⟫ := by
      have h : bary v b x = ‖grad v b‖ * (Real.sin (dihedral v a b) * ⟪x - X, D.a⟫) := by
        have e := bary_sub v b x X
        rw [H.X_b, sub_zero] at e
        rw [e]
        conv_lhs => rw [hgj]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (x - X) D.a, real_inner_comm (x - X) D.b, z2, mul_zero, sub_zero]
      rw [h] at hxb
      have h' := pos_of_mul_pos_right hxb (norm_nonneg _)
      exact pos_of_mul_pos_right h' (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).le
    have arg0 : (D.pos x).arg = 0 := by
      rw [Complex.arg_eq_zero_iff]
      simp only [EdgeWedge.pos, hf]
      exact ⟨z1.le, z2⟩
    rw [EdgeWedge.cosine, arg0, mul_zero, Real.cos_zero]
  have optical : D.cosine (y (-δ)) ^ 2 + D.cosine (y δ) ^ 2 -
      2 * D.cosine (y (-δ)) * D.cosine (y δ) * Real.cos (D.ν * Real.pi) ≠
        Real.sin (D.ν * Real.pi) ^ 2 := by
    rw [azimuth _ aminus bminus, azimuth _ aplus bplus]
    intro h
    have trig := Real.sin_sq_add_cos_sq (D.ν * Real.pi)
    have c1 : Real.cos (D.ν * Real.pi) = 1 := by
      have : (Real.cos (D.ν * Real.pi) - 1) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp c1
    have νk : D.ν = 2 * (k : ℝ) := by
      have h' : (D.ν - 2 * (k : ℝ)) * Real.pi = 0 := by linear_combination -hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right Real.pi_pos.ne')
    have kpos : 0 < k := by
      have h' := D.ν_pos
      rw [νk] at h'
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    refine H.active.2 ⟨(2 * k).toNat, by omega, ?_⟩
    have cast : (((2 * k).toNat : ℕ) : ℝ) = 2 * (k : ℝ) := by
      have h' : (((2 * k).toNat : ℕ) : ℤ) = 2 * k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h'
    rw [cast, ← νk, hν, div_div_cancel₀ Real.pi_pos.ne']
  have inW (u : ℝ) (hu : u ∈ Icc (-δ) δ) (hb : 0 < bary v b (y u)) :
      y u ∈ edgeRegion v a b := ⟨Or.inr hb, other u hu⟩
  have ev := D.eventually_meets y hδ qpos (by
    rw [eX, EdgeWedge.distSq, hf, sub_self, inner_zero_left, inner_zero_left]; ring)
    eqd rfl (inside _) (inside _) (inW _ md bminus) (inW _ dm bplus) optical
  have openA : IsOpen {x : Point | ∀ m, m ≠ a → m ≠ b → 0 < bary v m x} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_bary m)
  have evA := ContinuousMap.eventually_mapsTo (f := y) isCompact_Icc openA other
  filter_upwards [ev, evA] with z z1 z2 hz
  obtain ⟨Γ, hΓ, -, hs⟩ := hz
  have h := z1 Γ hΓ hs
  push Not at h
  obtain ⟨t, ht, h'⟩ := h
  have zin : Inside v (z t) := by
    rw [← hs, ← lift_space]
    exact (lift (Γ t)).property.1
  have h'' : ¬ (0 < bary v a (z t) ∨ 0 < bary v b (z t)) := fun h => h' ⟨h, z2 ht⟩
  push Not at h''
  exact ⟨t, ht, le_antisymm h''.1 (zin a), le_antisymm h''.2 (zin b)⟩

/-- Rays close to a ray through the planar triangle visit its corners in order. -/
theorem eventually_ordered {y : Path} (hy : y ∈ rays v L) {t₁ t₂ : ℝ}
    (h1 : 0 < t₁) (h12 : t₁ < t₂) (h2 : t₂ < L)
    (eX : y 0 = X) (eP : y t₁ = P) (eQ : y t₂ = Q) :
    ∀ᶠ z : Path in 𝓝 y, z ∈ rays v L → OrderedPlanarVisit z L X P Q := by
  have hv := H.independent
  have hL := H.pos
  have hlip := lipschitz_of_periodicRay hy
  have hper := PeriodicRay.periodic hy
  have eL : y L = X := by
    rw [← eX, ← hper 0, zero_add]
  have d1 (s t : ℝ) (h : s ≤ t) : dist (y s) (y t) ≤ t - s := by
    have h' := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h'
  -- the three legs are saturated
  have l1 : dist X P ≤ t₁ := by
    have h := d1 0 t₁ h1.le
    rwa [eX, eP, sub_zero] at h
  have l2 : dist P Q ≤ t₂ - t₁ := by
    have h := d1 t₁ t₂ h12.le
    rwa [eP, eQ] at h
  have l3 : dist Q X ≤ L - t₂ := by
    have h := d1 t₂ L h2.le
    rwa [eQ, eL] at h
  have hp := H.perimeter
  have n1 : dist X P = t₁ := by linarith
  have n2 : dist P Q = t₂ - t₁ := by linarith
  have n3 : dist Q X = L - t₂ := by linarith
  have leg {s t u : ℝ} (hst : s < t) (h : dist (y s) (y t) = t - s) (hu : u ∈ Icc s t) :
      y u = (1 - (u - s) / (t - s)) • y s + ((u - s) / (t - s)) • y t := by
    rw [side hlip hst h hu]
    module
  -- a small time
  obtain ⟨δ, hδ, s1, s2, s3⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ < t₁ ∧ 4 * δ < t₂ - t₁ ∧
      4 * δ < L - t₂ := by
    have hm : 0 < min t₁ (min (t₂ - t₁) (L - t₂)) :=
      lt_min h1 (lt_min (by linarith) (by linarith))
    refine ⟨min t₁ (min (t₂ - t₁) (L - t₂)) / 8, by linarith, ?_, ?_, ?_⟩
    · linarith [min_le_left t₁ (min (t₂ - t₁) (L - t₂))]
    · linarith [(min_le_right t₁ (min (t₂ - t₁) (L - t₂))).trans (min_le_left _ _)]
    · linarith [(min_le_right t₁ (min (t₂ - t₁) (L - t₂))).trans (min_le_right _ _)]
  -- the points of the legs next to the corners
  have legXP (u : ℝ) (hu : u ∈ Icc 0 t₁) (m : Face) :
      bary v m (y u) = (1 - u / t₁) * bary v m X + u / t₁ * bary v m P := by
    have e := leg h1 (by rw [eX, eP, n1, sub_zero]) hu
    rw [sub_zero, sub_zero, eX, eP] at e
    rw [e, bary_combination _ _ _ (sub_add_cancel _ _)]
  have legPQ (u : ℝ) (hu : u ∈ Icc t₁ t₂) (m : Face) :
      bary v m (y u) = (1 - (u - t₁) / (t₂ - t₁)) * bary v m P +
        (u - t₁) / (t₂ - t₁) * bary v m Q := by
    have e := leg h12 (by rw [eP, eQ, n2]) hu
    rw [eP, eQ] at e
    rw [e, bary_combination _ _ _ (sub_add_cancel _ _)]
  have legQX (u : ℝ) (hu : u ∈ Icc t₂ L) (m : Face) :
      bary v m (y u) = (1 - (u - t₂) / (L - t₂)) * bary v m Q +
        (u - t₂) / (L - t₂) * bary v m X := by
    have e := leg h2 (by rw [eQ, eL, n3]) hu
    rw [eQ, eL] at e
    rw [e, bary_combination _ _ _ (sub_add_cancel _ _)]
  -- the velocities at the marked point
  have yplus : y δ - X = δ • unitFlight X P := by
    have e := leg (u := δ) h1 (by rw [eX, eP, n1, sub_zero]) ⟨hδ.le, by linarith⟩
    rw [sub_zero, sub_zero, eX, eP] at e
    have h : dist X P • unitFlight X P = P - X := by
      rw [dist_comm, dist_eq_norm]
      exact NormedSpace.norm_smul_normalize (P - X)
    have h' : unitFlight X P = t₁⁻¹ • (P - X) := by
      rw [← h, n1, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    rw [e, h']
    module
  have yminus : y (-δ) - X = (-δ) • unitFlight Q X := by
    have e := leg (u := -δ + L) h2 (by rw [eQ, eL, n3]) ⟨by linarith, by linarith⟩
    rw [eQ, eL, hper] at e
    have h : dist Q X • unitFlight Q X = X - Q := by
      rw [dist_comm, dist_eq_norm]
      exact NormedSpace.norm_smul_normalize (X - Q)
    have hw : L - t₂ ≠ 0 := by linarith
    have h' : unitFlight Q X = (L - t₂)⁻¹ • (X - Q) := by
      rw [← h, n3, smul_smul, inv_mul_cancel₀ hw, one_smul]
    have r : (-δ + L - t₂) / (L - t₂) = 1 - δ / (L - t₂) := by
      field_simp
      ring
    rw [e, r, h']
    module
  have pos2 {lam α β : ℝ} (h0 : 0 ≤ lam) (h1' : lam ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
      (hor : 0 < α ∧ lam < 1 ∨ 0 < β ∧ 0 < lam) : 0 < (1 - lam) * α + lam * β := by
    rcases hor with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg h0 hβ)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hα) (mul_pos h' h)
  have frac {u w : ℝ} (hw : 0 < w) (h0 : 0 ≤ u) (h : u < w) : 0 ≤ u / w ∧ u / w < 1 :=
    ⟨div_nonneg h0 hw.le, (div_lt_one hw).mpr h⟩
  have frac' {u w : ℝ} (hw : 0 < w) (h0 : 0 < u) (h : u ≤ w) : 0 < u / w ∧ u / w ≤ 1 :=
    ⟨div_pos h0 hw, (div_le_one hw).mpr h⟩
  -- coordinates near the marked point
  have nearX (u : ℝ) (hu : u ∈ Icc (-δ) δ) (m : Face) (hm : 0 < bary v m X)
      (hmP : 0 ≤ bary v m P) (hmQ : 0 ≤ bary v m Q) : 0 < bary v m (y u) := by
    rcases le_total 0 u with h | h
    · rw [legXP u ⟨h, by linarith [hu.2]⟩]
      have f := frac h1 h (by linarith [hu.2])
      exact pos2 f.1 f.2.le hm.le hmP (Or.inl ⟨hm, f.2⟩)
    · rw [← hper u, legQX (u + L) ⟨by linarith [hu.1], by linarith⟩]
      have f := frac' (u := u + L - t₂) (w := L - t₂) (by linarith) (by linarith [hu.1])
        (by linarith)
      exact pos2 f.1.le f.2 hmQ hm.le (Or.inr ⟨hm, f.1⟩)
  have Qb := H.Q_b
  have nearP (u : ℝ) (hu : u ∈ Icc (-δ) δ) (m : Face) (hm : 0 < bary v m P)
      (hmX : 0 ≤ bary v m X) (hmQ : 0 ≤ bary v m Q) : 0 < bary v m (y (u + t₁)) := by
    rcases le_total 0 u with h | h
    · rw [legPQ (u + t₁) ⟨by linarith, by linarith [hu.2]⟩]
      have f := frac (u := u + t₁ - t₁) (w := t₂ - t₁) (by linarith) (by linarith)
        (by linarith [hu.2])
      exact pos2 f.1 f.2.le hm.le hmQ (Or.inl ⟨hm, f.2⟩)
    · rw [legXP (u + t₁) ⟨by linarith [hu.1], by linarith⟩]
      have f := frac' (u := u + t₁) (w := t₁) h1 (by linarith [hu.1]) (by linarith)
      exact pos2 f.1.le f.2 hmX hm.le (Or.inr ⟨hm, f.1⟩)
  have nearQ (u : ℝ) (hu : u ∈ Icc (-δ) δ) (m : Face) (hm : 0 < bary v m Q)
      (hmX : 0 ≤ bary v m X) (hmP : 0 ≤ bary v m P) : 0 < bary v m (y (u + t₂)) := by
    rcases le_total 0 u with h | h
    · rw [legQX (u + t₂) ⟨by linarith, by linarith [hu.2]⟩]
      have f := frac (u := u + t₂ - t₂) (w := L - t₂) (by linarith) (by linarith)
        (by linarith [hu.2])
      exact pos2 f.1 f.2.le hm.le hmX (Or.inl ⟨hm, f.2⟩)
    · rw [legPQ (u + t₂) ⟨by linarith [hu.1], by linarith⟩]
      have f := frac' (u := u + t₂ - t₁) (w := t₂ - t₁) (by linarith) (by linarith [hu.1])
        (by linarith)
      exact pos2 f.1.le f.2 hmP hm.le (Or.inr ⟨hm, f.1⟩)
  have Xc := H.X_c
  have Xd := H.X_d
  have Pb := H.P_b
  have Pd := H.P_d
  have Qc := H.Q_c
  have dm : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have md : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have nn (m : Face) : 0 ≤ bary v m X ∧ 0 ≤ bary v m P ∧ 0 ≤ bary v m Q := by
    rcases four_label_cases H.four m with rfl | rfl | rfl | rfl
    · exact ⟨H.X_a.ge, H.P_a.ge, H.Q_a.ge⟩
    · exact ⟨H.X_b.ge, H.P_b.le, H.Q_b.le⟩
    · exact ⟨H.X_c.le, H.P_c.ge, H.Q_c.le⟩
    · exact ⟨H.X_d.le, H.P_d.le, H.Q_d.ge⟩
  -- the other faces stay away near the marked point
  have other (u : ℝ) (hu : u ∈ Icc (-δ) δ) (m : Face) (hma : m ≠ a) (hmb : m ≠ b) :
      0 < bary v m (y u) := by
    rcases four_label_cases H.four m with rfl | rfl | rfl | rfl
    · exact (hma rfl).elim
    · exact (hmb rfl).elim
    · exact nearX u hu _ H.X_c H.P_c.ge H.Q_c.le
    · exact nearX u hu _ H.X_d H.P_d.le H.Q_d.ge
  -- the active edge
  have meets := H.eventually_active (L := L) (y := y) hy hδ eX yplus yminus other
    (by
      rw [legXP δ ⟨hδ.le, by linarith⟩]
      have f := frac' h1 hδ (by linarith : δ ≤ t₁)
      exact pos2 f.1.le f.2 H.X_b.ge H.P_b.le (Or.inr ⟨H.P_b, f.1⟩))
    (by
      rw [← hper (-δ), legQX (-δ + L) ⟨by linarith, by linarith⟩]
      have f := frac (u := -δ + L - t₂) (w := L - t₂) (by linarith) (by linarith) (by linarith)
      exact pos2 f.1 f.2.le H.Q_b.le H.X_b.ge (Or.inl ⟨H.Q_b, f.2⟩))
    (by rw [legXP δ ⟨hδ.le, by linarith⟩, H.X_a, H.P_a, mul_zero, mul_zero, add_zero])
    (by rw [← hper (-δ), legQX (-δ + L) ⟨by linarith, by linarith⟩, H.Q_a, H.X_a, mul_zero,
          mul_zero, add_zero])
  -- the two mirror faces
  have mirrorP := H.eventually_mirror (L := L) (y := y) (m := c) (n := d) (t := t₁) (δ := δ)
    H.right_c (fun f => by
      rcases four_label_cases H.four f with h | h | h | h <;> simp [h]) hδ
    (by rw [eP]; exact H.P_c)
    (by
      rw [legXP (t₁ - δ) ⟨by linarith, by linarith⟩]
      have f := frac (u := t₁ - δ) (w := t₁) h1 (by linarith) (by linarith)
      exact pos2 f.1 f.2.le H.X_c.le H.P_c.ge (Or.inl ⟨H.X_c, f.2⟩))
    (by
      rw [legPQ (t₁ + δ) ⟨by linarith, by linarith⟩, H.P_c, mul_zero, zero_add]
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) H.Q_c.le)
    (fun s hs => ⟨nearP s hs _ H.P_d H.X_d.le H.Q_d.ge, nearP s hs _ H.P_b H.X_b.ge H.Q_b.le⟩)
  have mirrorQ := H.eventually_mirror (L := L) (y := y) (m := d) (n := c) (t := t₂) (δ := δ)
    H.right_d (fun f => by
      rcases four_label_cases H.four f with h | h | h | h <;> simp [h]) hδ
    (by rw [eQ]; exact H.Q_d)
    (by
      rw [legPQ (t₂ - δ) ⟨by linarith, by linarith⟩, H.Q_d, mul_zero, add_zero]
      have f := frac (u := t₂ - δ - t₁) (w := t₂ - t₁) (by linarith) (by linarith)
        (by linarith)
      exact mul_pos (by linarith [f.2]) H.P_d)
    (by
      rw [legQX (t₂ + δ) ⟨by linarith, by linarith⟩, H.Q_d, mul_zero, zero_add]
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) H.X_d.le)
    (fun s hs => ⟨nearQ s hs _ H.Q_c H.X_c.le H.P_c.ge, nearQ s hs _ H.Q_b H.X_b.ge H.P_b.le⟩)
  filter_upwards [meets, mirrorP, mirrorQ] with z z1 z2 z3 hz
  obtain ⟨t, ht, ha, hb⟩ := z1 hz
  obtain ⟨s, hs, hc⟩ := z2 hz
  obtain ⟨r, hr, hd⟩ := z3 hz
  have zlip := lipschitz_of_periodicRay hz
  have zper := PeriodicRay.periodic hz
  have zd (s t : ℝ) (h : s ≤ t) : dist (z s) (z t) ≤ t - s := by
    have h' := zlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h'
  have o1 : t < s + t₁ := by linarith [ht.2, hs.1]
  have o2 : s + t₁ < r + t₂ := by linarith [hs.2, hr.1]
  have o3 : r + t₂ < t + L := by linarith [hr.2, ht.1]
  have short : dist (z t) (z (s + t₁)) + dist (z (s + t₁)) (z (r + t₂)) +
      dist (z (r + t₂)) (z t) ≤ L := by
    have h1' := zd _ _ o1.le
    have h2' := zd _ _ o2.le
    have h3' := zd _ _ o3.le
    rw [zper t] at h3'
    linarith
  obtain ⟨c1, c2, c3⟩ := H.unique ha hb hc hd short
  exact ⟨t, s + t₁, r + t₂, o1, o2, o3, c1, c2, c3⟩

/-- Every time shift of a ray visiting the three corners in order has a
neighbourhood of rays that visit them in the same order. -/
theorem openEdge {y : Path} (hy : y ∈ rays v L) (h : OrderedPlanarVisit y L X P Q) :
    OpenEdgePlanarVisits v L y X P Q := by
  obtain ⟨t₀, t₁, t₂, h1, h12, h2, eX, eP, eQ⟩ := h
  set y₀ := shiftPath y t₀ with hy₀
  have hy0 : y₀ ∈ rays v L := periodicRay_shiftPath hy t₀
  have ev := H.eventually_ordered hy0 (t₁ := t₁ - t₀) (t₂ := t₂ - t₀) (by linarith)
    (by linarith) (by linarith) (by change y (0 + t₀) = X; rw [zero_add, eX])
    (by change y (t₁ - t₀ + t₀) = P; rw [sub_add_cancel, eP])
    (by change y (t₂ - t₀ + t₀) = Q; rw [sub_add_cancel, eQ])
  rintro w ⟨r, rfl⟩
  have back : Tendsto (fun q : Path => shiftPath q (t₀ - r)) (𝓝 (timeShift y r)) (𝓝 y₀) := by
    have e : shiftPath (timeShift y r) (t₀ - r) = y₀ := by
      ext u : 1
      change y (u + (t₀ - r) + r) = y (u + t₀)
      congr 1
      ring
    rw [← e]
    exact (continuous_shiftPath_apply (t₀ - r)).tendsto _
  obtain ⟨U, hU, hUo, hmem⟩ := mem_nhds_iff.mp (back.eventually ev) |>.imp fun U hU =>
    (⟨hU.1, hU.2.1, hU.2.2⟩ : _ ∧ _ ∧ _)
  refine ⟨U, hUo, hmem, fun q hq => ?_⟩
  obtain ⟨a', b', c', hab, hbc, hca, qa, qb, qc⟩ := hU hq.1 (periodicRay_shiftPath hq.2 _)
  exact ⟨a' + (t₀ - r), b' + (t₀ - r), c' + (t₀ - r), by linarith, by linarith, by linarith,
    qa, qb, qc⟩

end PlanarLoop

end HearingTetrahedra.Wave.OrbitCover
