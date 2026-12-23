import HearingTetrahedra.Wave.ImageEvaluation.ImageLawTurns
import HearingTetrahedra.Wave.ImageEvaluation.ActiveContacts
import HearingTetrahedra.Wave.ImageEvaluation.VertexClock
import HearingTetrahedra.Wave.ImageEvaluation.VertexLength
import HearingTetrahedra.Wave.PeriodicTrace.ComponentCoverPolygon
import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedSymmetry
import HearingTetrahedra.Wave.FirstArrival.DiameterGap
import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverHull

/-!
# Silent carriers visit no vertex, and the image law is open in them

The image law at the vertices. A ray of period at most the first active time through a vertex is
the retraced altitude at a product vertex. In a silent carrier the three edges at this vertex
have image angles, which forces a wedge of angle `π / 3` with equal face gradients. An explicit
family of periodic rays then joins the altitude to a ray through an active edge of the opposite
face. Hence no ray of a silent carrier visits a vertex, and the image law is open.
-/

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- An image angle below `π` has cosine zero or at least one half. -/
private theorem cos_of_imageAngle {θ : ℝ} (h : ImageAngle θ) (hθ : θ < Real.pi) :
    Real.cos θ = 0 ∨ 1 / 2 ≤ Real.cos θ := by
  obtain ⟨n, hn, rfl⟩ := h
  have h1 : n ≠ 1 := by
    rintro rfl
    rw [Nat.cast_one, div_one] at hθ
    exact lt_irrefl _ hθ
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · exact Or.inl (by rw [Nat.cast_ofNat, Real.cos_pi_div_two])
  · refine Or.inr ?_
    rw [← Real.cos_pi_div_three]
    have h4 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    refine Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
      (by linarith [Real.pi_pos]) ?_
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4

/-- The barycentric coordinates at a displacement from a vertex. -/
private theorem bary_vertex_add (hv : AffineIndependent ℝ v) (k j : Fin 4) (x : Point) :
    bary v k (v j + x) = (if k = j then 1 else 0) + ⟪grad v k, x⟫ := by
  have h := bary_sub v k (v j + x) (v j)
  rw [add_sub_cancel_left, bary_vertex v hv] at h
  linarith

/-- The displacements from the vertex to the feet of the common perpendicular of two opposite
edges of a wedge of angle `π / 3`, and to the foot of the altitude, through their pairings with the
face gradients. -/
private theorem exists_wedge_vectors {g ga gb gm : Point} {S C G : ℝ} (hS : 0 < S) (hC : 0 < C)
    (hGdef : G = S + C) (hsum : g = -(ga + gb + gm))
    (haa : ⟪ga, ga⟫ = S) (hbb : ⟪gb, gb⟫ = S) (hab : ⟪ga, gb⟫ = -(S / 2)) (hmm : ⟪gm, gm⟫ = C)
    (hma : ⟪gm, ga⟫ = 0) (hmb : ⟪gm, gb⟫ = 0) (hgg : ⟪g, g⟫ = G) :
    ∃ E Q F : Point, Q - E = -(G⁻¹ • (gm + gb)) ∧ F = -(G⁻¹ • g) ∧
      (⟪ga, E⟫ = 0 ∧ ⟪gb, E⟫ = S / G ∧ ⟪gm, E⟫ = C / G ∧ ⟪g, E⟫ = -1) ∧
      (⟪ga, Q⟫ = S / (2 * G) ∧ ⟪gb, Q⟫ = 0 ∧ ⟪gm, Q⟫ = 0 ∧ ⟪g, Q⟫ = -(S / (2 * G))) ∧
      (⟪ga, F⟫ = S / (2 * G) ∧ ⟪gb, F⟫ = S / (2 * G) ∧ ⟪gm, F⟫ = C / G ∧ ⟪g, F⟫ = -1) := by
  have hG : 0 < G := hGdef ▸ add_pos hS hC
  have hba : ⟪gb, ga⟫ = -(S / 2) := by rw [real_inner_comm, hab]
  have ham : ⟪ga, gm⟫ = 0 := by rw [real_inner_comm, hma]
  have hbm : ⟪gb, gm⟫ = 0 := by rw [real_inner_comm, hmb]
  refine ⟨G⁻¹ • (gm + (2 / 3 : ℝ) • ga + (4 / 3 : ℝ) • gb),
    G⁻¹ • ((2 / 3 : ℝ) • ga + (1 / 3 : ℝ) • gb), -(G⁻¹ • g), by module, rfl, ?_, ?_, ?_⟩
  · have h1 : ⟪ga, G⁻¹ • (gm + (2 / 3 : ℝ) • ga + (4 / 3 : ℝ) • gb)⟫ = 0 := by
      simp only [inner_smul_right, inner_add_right, ham, haa, hab]
      ring
    have h2 : ⟪gb, G⁻¹ • (gm + (2 / 3 : ℝ) • ga + (4 / 3 : ℝ) • gb)⟫ = S / G := by
      simp only [inner_smul_right, inner_add_right, hbm, hba, hbb]
      ring
    have h3 : ⟪gm, G⁻¹ • (gm + (2 / 3 : ℝ) • ga + (4 / 3 : ℝ) • gb)⟫ = C / G := by
      simp only [inner_smul_right, inner_add_right, hmm, hma, hmb]
      ring
    refine ⟨h1, h2, h3, ?_⟩
    nth_rw 1 [hsum]
    rw [inner_neg_left, inner_add_left, inner_add_left, h1, h2, h3, zero_add, ← add_div, ← hGdef,
      div_self hG.ne']
  · have h1 : ⟪ga, G⁻¹ • ((2 / 3 : ℝ) • ga + (1 / 3 : ℝ) • gb)⟫ = S / (2 * G) := by
      simp only [inner_smul_right, inner_add_right, haa, hab]
      ring
    have h2 : ⟪gb, G⁻¹ • ((2 / 3 : ℝ) • ga + (1 / 3 : ℝ) • gb)⟫ = 0 := by
      simp only [inner_smul_right, inner_add_right, hba, hbb]
      ring
    have h3 : ⟪gm, G⁻¹ • ((2 / 3 : ℝ) • ga + (1 / 3 : ℝ) • gb)⟫ = 0 := by
      simp only [inner_smul_right, inner_add_right, hma, hmb]
      ring
    refine ⟨h1, h2, h3, ?_⟩
    nth_rw 1 [hsum]
    rw [inner_neg_left, inner_add_left, inner_add_left, h1, h2, h3, add_zero, add_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsum]
      simp only [inner_neg_right, inner_smul_right, inner_add_right, haa, hab, ham]
      ring
    · rw [hsum]
      simp only [inner_neg_right, inner_smul_right, inner_add_right, hba, hbb, hbm]
      ring
    · rw [hsum]
      simp only [inner_neg_right, inner_smul_right, inner_add_right, hma, hmb, hmm]
      ring
    · rw [inner_neg_right, inner_smul_right, hgg, inv_mul_cancel₀ hG.ne']

/-- The corners of the wedge paths lie on the faces of their contact word. -/
private theorem wedge_corners_mem (hv : AffineIndependent ℝ v) {j a b m : Fin 4}
    (hcover : ∀ k : Fin 4, k = j ∨ k = a ∨ k = b ∨ k = m)
    (haj : a ≠ j) (hbj : b ≠ j) (hmj : m ≠ j) {S C G : ℝ} (hS : 0 < S) (hC : 0 < C)
    (hGdef : G = S + C) {E Q F : Point}
    (tE : ⟪grad v a, E⟫ = 0 ∧ ⟪grad v b, E⟫ = S / G ∧ ⟪grad v m, E⟫ = C / G ∧
      ⟪grad v j, E⟫ = -1)
    (tQ : ⟪grad v a, Q⟫ = S / (2 * G) ∧ ⟪grad v b, Q⟫ = 0 ∧ ⟪grad v m, Q⟫ = 0 ∧
      ⟪grad v j, Q⟫ = -(S / (2 * G)))
    (tF : ⟪grad v a, F⟫ = S / (2 * G) ∧ ⟪grad v b, F⟫ = S / (2 * G) ∧ ⟪grad v m, F⟫ = C / G ∧
      ⟪grad v j, F⟫ = -1)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ![v j + ((1 - l) • F + l • E), v j + l • E, v j + l • Q, v j + l • E] ∈
      closedWordPositions v ![{j}, {a}, {m, b}, {a}] := by
  have hG : 0 < G := hGdef ▸ add_pos hS hC
  have hbar : ∀ (x : Point) (k : Fin 4),
      bary v k (v j + x) = (if k = j then 1 else 0) + ⟪grad v k, x⟫ :=
    fun x k => bary_vertex_add hv k j x
  have hl0 := hl.1
  have hl1 : 0 ≤ 1 - l := by linarith [hl.2]
  have hSG : 0 ≤ S / G := (div_pos hS hG).le
  have hCG : 0 ≤ C / G := (div_pos hC hG).le
  have hSG2 : 0 ≤ S / (2 * G) := (div_pos hS (by positivity)).le
  have hSG1 : S / (2 * G) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have vals : ∀ (x : Point) (cj ca cb cm : ℝ), ⟪grad v j, x⟫ = cj → ⟪grad v a, x⟫ = ca →
      ⟪grad v b, x⟫ = cb → ⟪grad v m, x⟫ = cm → 0 ≤ 1 + cj → 0 ≤ ca → 0 ≤ cb → 0 ≤ cm →
      Inside v (v j + x) ∧ bary v j (v j + x) = 1 + cj ∧ bary v a (v j + x) = ca ∧
        bary v b (v j + x) = cb ∧ bary v m (v j + x) = cm := by
    intro x cj ca cb cm ej ea eb em nj na nb nm
    have kj : bary v j (v j + x) = 1 + cj := by rw [hbar, if_pos rfl, ej]
    have ka : bary v a (v j + x) = ca := by rw [hbar, if_neg haj, ea, zero_add]
    have kb : bary v b (v j + x) = cb := by rw [hbar, if_neg hbj, eb, zero_add]
    have km : bary v m (v j + x) = cm := by rw [hbar, if_neg hmj, em, zero_add]
    refine ⟨fun k => ?_, kj, ka, kb, km⟩
    rcases hcover k with rfl | rfl | rfl | rfl
    exacts [kj ▸ nj, ka ▸ na, kb ▸ nb, km ▸ nm]
  have h0 := vals ((1 - l) • F + l • E) (-1) ((1 - l) * (S / (2 * G)))
    ((1 - l) * (S / (2 * G)) + l * (S / G)) (C / G)
    (by rw [inner_add_right, inner_smul_right, inner_smul_right, tF.2.2.2, tE.2.2.2]; ring)
    (by rw [inner_add_right, inner_smul_right, inner_smul_right, tF.1, tE.1]; ring)
    (by rw [inner_add_right, inner_smul_right, inner_smul_right, tF.2.1, tE.2.1])
    (by rw [inner_add_right, inner_smul_right, inner_smul_right, tF.2.2.1, tE.2.2.1]; ring)
    (by norm_num) (mul_nonneg hl1 hSG2)
    (add_nonneg (mul_nonneg hl1 hSG2) (mul_nonneg hl0 hSG)) hCG
  have h1 := vals (l • E) (-l) 0 (l * (S / G)) (l * (C / G))
    (by rw [inner_smul_right, tE.2.2.2]; ring)
    (by rw [inner_smul_right, tE.1, mul_zero])
    (by rw [inner_smul_right, tE.2.1])
    (by rw [inner_smul_right, tE.2.2.1])
    (by linarith [hl.2]) le_rfl (mul_nonneg hl0 hSG) (mul_nonneg hl0 hCG)
  have h2 := vals (l • Q) (-(l * (S / (2 * G)))) (l * (S / (2 * G))) 0 0
    (by rw [inner_smul_right, tQ.2.2.2, mul_neg])
    (by rw [inner_smul_right, tQ.1])
    (by rw [inner_smul_right, tQ.2.1, mul_zero])
    (by rw [inner_smul_right, tQ.2.2.1, mul_zero])
    (by nlinarith [mul_le_mul hl.2 hSG1 hSG2 zero_le_one]) (mul_nonneg hl0 hSG2) le_rfl le_rfl
  intro i _
  fin_cases i
  · refine ⟨h0.1, fun k hk => ?_⟩
    rw [show k = j from Finset.mem_singleton.mp hk]
    exact h0.2.1.trans (by ring)
  · refine ⟨h1.1, fun k hk => ?_⟩
    rw [show k = a from Finset.mem_singleton.mp hk]
    exact h1.2.2.1
  · refine ⟨h2.1, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact h2.2.2.2.2
    · rw [show k = b from Finset.mem_singleton.mp hk]
      exact h2.2.2.2.1
  · refine ⟨h1.1, fun k hk => ?_⟩
    rw [show k = a from Finset.mem_singleton.mp hk]
    exact h1.2.2.1

/-- The leg directions of the wedge paths obey the reflection law of their contact word. -/
private theorem wedge_law {j a b m : Fin 4}
    (hsum : grad v j = -(grad v a + grad v b + grad v m)) (c : ℝ) :
    ∀ i : Fin 4, ∀ w : Point,
      (∀ f ∈ (![{j}, {a}, {m, b}, {a}] : Fin 4 → Finset (Fin 4)) i, ⟪grad v f, w⟫ = 0) →
      ⟪w, (![c • grad v j, -(c • (grad v m + grad v b)), c • (grad v m + grad v b),
          -(c • grad v j)] : Fin 4 → Point) (i - 1)⟫ =
        ⟪w, (![c • grad v j, -(c • (grad v m + grad v b)), c • (grad v m + grad v b),
          -(c • grad v j)] : Fin 4 → Point) i⟫ := by
  intro i w hw
  have key : ⟪grad v a, w⟫ = 0 →
      ⟪w, c • grad v j⟫ = ⟪w, -(c • (grad v m + grad v b))⟫ := by
    intro ha
    rw [real_inner_comm] at ha
    rw [hsum]
    simp only [inner_smul_right, inner_neg_right, inner_add_right, ha]
    ring
  fin_cases i
  · have h := hw j (Finset.mem_singleton_self j)
    rw [real_inner_comm] at h
    change ⟪w, -(c • grad v j)⟫ = ⟪w, c • grad v j⟫
    rw [inner_neg_right, inner_smul_right, h, mul_zero, neg_zero]
  · exact key (hw a (Finset.mem_singleton_self a))
  · have h1 := hw m (Finset.mem_insert_self _ _)
    have h2 := hw b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [real_inner_comm] at h1 h2
    change ⟪w, -(c • (grad v m + grad v b))⟫ = ⟪w, c • (grad v m + grad v b)⟫
    simp only [inner_neg_right, inner_smul_right, inner_add_right, h1, h2, add_zero, mul_zero,
      neg_zero]
  · change ⟪w, c • (grad v m + grad v b)⟫ = ⟪w, -(c • grad v j)⟫
    have h := key (hw a (Finset.mem_singleton_self a))
    rw [inner_neg_right] at h ⊢
    rw [h, neg_neg]

/-- At a product vertex with a wedge of angle `π / 3` and equal face gradients, periodic rays of
twice the altitude join the retraced altitude to a ray through a relative interior point of an edge
of the opposite face. -/
private theorem exists_wedge_family (hv : AffineIndependent ℝ v) {j a b m : Fin 4}
    (hcover : ∀ k : Fin 4, k = j ∨ k = a ∨ k = b ∨ k = m)
    (haj : a ≠ j) (hbj : b ≠ j) (hmj : m ≠ j) {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (hsum : grad v j = -(grad v a + grad v b + grad v m))
    (haa : ⟪grad v a, grad v a⟫ = S) (hbb : ⟪grad v b, grad v b⟫ = S)
    (hab : ⟪grad v a, grad v b⟫ = -(S / 2)) (hmm : ⟪grad v m, grad v m⟫ = C)
    (hma : ⟪grad v m, grad v a⟫ = 0) (hmb : ⟪grad v m, grad v b⟫ = 0) :
    ∃ x : Icc (0 : ℝ) 1 → Path, Continuous x ∧
      (∀ l, PeriodicRay v (2 * altitude v j) (x l)) ∧
      (∀ s ∈ Icc (0 : ℝ) (altitude v j),
        x ⟨0, by norm_num⟩ (altitude v j - s) = v j - s • (‖grad v j‖⁻¹ • grad v j) ∧
        x ⟨0, by norm_num⟩ (altitude v j + s) = v j - s • (‖grad v j‖⁻¹ • grad v j)) ∧
      bary v j (x ⟨1, by norm_num⟩ 0) = 0 ∧ bary v a (x ⟨1, by norm_num⟩ 0) = 0 ∧
      0 < bary v b (x ⟨1, by norm_num⟩ 0) ∧ 0 < bary v m (x ⟨1, by norm_num⟩ 0) := by
  set g := grad v j with hg
  set r := ‖g‖ with hr
  set G := S + C with hGdef
  have hG : 0 < G := by positivity
  have ham : ⟪grad v a, grad v m⟫ = 0 := by rw [real_inner_comm, hma]
  have hbm : ⟪grad v b, grad v m⟫ = 0 := by rw [real_inner_comm, hmb]
  have hba : ⟪grad v b, grad v a⟫ = -(S / 2) := by rw [real_inner_comm, hab]
  have hrr : r ^ 2 = G := by
    rw [hr, ← real_inner_self_eq_norm_sq, hsum, inner_neg_neg]
    simp only [inner_add_left, inner_add_right, haa, hbb, hab, hba, hmm, hma, hmb, ham, hbm]
    rw [hGdef]
    ring
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hrr
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have halt : altitude v j = r⁻¹ := rfl
  have hrinv : r⁻¹ * r⁻¹ = G⁻¹ := by rw [← mul_inv, ← sq, hrr]
  obtain ⟨E, Q, F, hQE, hF, tE, tQ, tF⟩ := exists_wedge_vectors (g := g) hS hC hGdef hsum haa
    hbb hab hmm hma hmb (by rw [real_inner_self_eq_norm_sq, ← hr, hrr])
  set u : Fin 4 → Point := ![r⁻¹ • g, -(r⁻¹ • (grad v m + grad v b)),
    r⁻¹ • (grad v m + grad v b), -(r⁻¹ • g)] with hu
  set J : Fin 4 → Finset (Fin 4) := ![{j}, {a}, {m, b}, {a}] with hJ
  set z : ℝ → Fin 4 → Point := fun l =>
    ![v j + ((1 - l) • F + l • E), v j + l • E, v j + l • Q, v j + l • E] with hz
  set stepLength : ℝ → Fin 4 → ℝ := fun l => ![(1 - l) * r⁻¹, l * r⁻¹, l * r⁻¹, (1 - l) * r⁻¹]
    with hstepLength
  have hun : ∀ i, ‖u i‖ = 1 := by
    have h1 : ‖r⁻¹ • g‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), ← hr, inv_mul_cancel₀ hr0.ne']
    have h2 : ‖grad v m + grad v b‖ = r := by
      have h3 : ‖grad v m + grad v b‖ ^ 2 = r ^ 2 := by
        rw [hrr, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, hmm, hmb, hbm, hbb]
        rw [hGdef]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hr0.le).mp h3
    have h4 : ‖r⁻¹ • (grad v m + grad v b)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), h2, inv_mul_cancel₀ hr0.ne']
    intro i
    fin_cases i
    · exact h1
    · exact (norm_neg _).trans h4
    · exact h4
    · exact (norm_neg _).trans h1
  have hr2 (c : ℝ) (n : Point) : (c * r⁻¹) • (r⁻¹ • n) = (c * G⁻¹) • n := by
    rw [smul_smul, mul_assoc, hrinv]
  have hstep : ∀ l i, z l (i + 1) - z l i = stepLength l i • u i := by
    intro l i
    fin_cases i
    · change (v j + l • E) - (v j + ((1 - l) • F + l • E)) = ((1 - l) * r⁻¹) • (r⁻¹ • g)
      rw [hr2, hF]
      module
    · change (v j + l • Q) - (v j + l • E) = (l * r⁻¹) • -(r⁻¹ • (grad v m + grad v b))
      rw [smul_neg, hr2, show v j + l • Q - (v j + l • E) = l • (Q - E) by module, hQE]
      module
    · change (v j + l • E) - (v j + l • Q) = (l * r⁻¹) • (r⁻¹ • (grad v m + grad v b))
      rw [hr2, show v j + l • E - (v j + l • Q) = -(l • (Q - E)) by module, hQE]
      module
    · change (v j + ((1 - l) • F + l • E)) - (v j + l • E) = ((1 - l) * r⁻¹) • -(r⁻¹ • g)
      rw [smul_neg ((1 - l) * r⁻¹), hr2, hF]
      module
  have hleg : ∀ l i, PeriodicTrace.legLength u (z l) i = stepLength l i := by
    intro l i
    rw [PeriodicTrace.legLength, hstep, inner_smul_right, real_inner_self_eq_norm_sq, hun, one_pow, mul_one]
  have hlen0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ stepLength l i := by
    intro l hl i
    have h1 : 0 ≤ (1 - l) * r⁻¹ := mul_nonneg (by linarith [hl.2]) (inv_nonneg.mpr hr0.le)
    have h2 : 0 ≤ l * r⁻¹ := mul_nonneg hl.1 (inv_nonneg.mpr hr0.le)
    fin_cases i
    exacts [h1, h2, h2, h1]
  have htot : ∀ l, ∑ i, PeriodicTrace.legLength u (z l) i = 2 * altitude v j := by
    intro l
    rw [Fin.sum_univ_four, hleg, hleg, hleg, hleg]
    change (1 - l) * r⁻¹ + l * r⁻¹ + l * r⁻¹ + (1 - l) * r⁻¹ = 2 * altitude v j
    rw [halt]
    ring
  have hmem : ∀ l ∈ Icc (0 : ℝ) 1, z l ∈ directedCorners v J u (2 * altitude v j) := by
    intro l hl
    refine ⟨wedge_corners_mem hv hcover haj hbj hmj hS hC hGdef tE tQ tF hl, fun i => ?_, htot l⟩
    rw [hleg]
    exact ⟨hlen0 l hl i, hstep l i⟩
  have law : ∀ i, ∀ w : Point, (∀ f ∈ J i, ⟪grad v f, w⟫ = 0) → ⟪w, u (i - 1)⟫ = ⟪w, u i⟫ :=
    wedge_law hsum r⁻¹
  have hL : 0 < 2 * altitude v j := by
    rw [halt]
    positivity
  have hex : ∀ l : Icc (0 : ℝ) 1, ∃ y : Path, ⇑y = polygonLoop (2 * altitude v j) u (z l) ∧
      PeriodicRay v (2 * altitude v j) y :=
    fun l => exists_periodicRay_of_directedCorners hL hun law (hmem l l.2)
  choose x hx hray using hex
  have hzc : Continuous z := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun l : ℝ => v j + ((1 - l) • F + l • E)
      fun_prop
    · change Continuous fun l : ℝ => v j + l • E
      fun_prop
    · change Continuous fun l : ℝ => v j + l • Q
      fun_prop
    · change Continuous fun l : ℝ => v j + l • E
      fun_prop
  have hcont : Continuous x := by
    refine ContinuousMap.continuous_of_continuous_uncurry x ?_
    have h1 : Continuous fun q : Icc (0 : ℝ) 1 × ℝ =>
        ((⟨z q.1, hmem q.1 q.1.2⟩ : directedCorners v J u (2 * altitude v j)), q.2) :=
      ((hzc.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
    refine (continuous_polygonLoop_directed.comp h1).congr fun q => ?_
    exact (congrFun (hx q.1) q.2).symm
  have piece : ∀ (l : Icc (0 : ℝ) 1) (k : ℕ) (t : ℝ), elapsed u (z l) k ≤ t →
      t ≤ elapsed u (z l) (k + 1) →
      x l t = z l (cornerIndex 3 k) + (t - elapsed u (z l) k) • u (cornerIndex 3 k) := by
    intro l k t h1 h2
    rw [hx]
    exact polygonLoop_piece hL (fun i => (hleg l i).symm ▸ hlen0 l l.2 i)
      (fun i => (hleg l i).symm ▸ hstep l i) (htot l) k h1 h2
  have hel : ∀ (l : ℝ) (k : ℕ), elapsed u (z l) (k + 1) =
      elapsed u (z l) k + stepLength l (cornerIndex 3 k) := by
    intro l k
    rw [elapsed, Finset.sum_range_succ, hleg]
    rfl
  have e0 : ∀ l : ℝ, elapsed u (z l) 0 = 0 := fun l => Finset.sum_range_zero _
  refine ⟨x, hcont, hray, fun s hs => ?_, ?_⟩
  · have e1 : elapsed u (z 0) 1 = r⁻¹ := by
      rw [hel, e0]
      change 0 + (1 - 0) * r⁻¹ = r⁻¹
      ring
    have e2 : elapsed u (z 0) 2 = r⁻¹ := by
      rw [hel, e1]
      change r⁻¹ + 0 * r⁻¹ = r⁻¹
      ring
    have e3 : elapsed u (z 0) 3 = r⁻¹ := by
      rw [hel, e2]
      change r⁻¹ + 0 * r⁻¹ = r⁻¹
      ring
    have e4 : elapsed u (z 0) 4 = r⁻¹ + r⁻¹ := by
      rw [hel, e3]
      change r⁻¹ + (1 - 0) * r⁻¹ = r⁻¹ + r⁻¹
      ring
    rw [halt] at hs ⊢
    have hFr : F = -(r⁻¹ • (r⁻¹ • g)) := by rw [smul_smul, hrinv, hF]
    constructor
    · rw [piece ⟨0, by norm_num⟩ 0 (r⁻¹ - s) (by rw [e0]; linarith [hs.2])
        (by change r⁻¹ - s ≤ elapsed u (z 0) 1; rw [e1]; linarith [hs.1]), e0, sub_zero]
      change v j + ((1 - 0 : ℝ) • F + (0 : ℝ) • E) + (r⁻¹ - s) • (r⁻¹ • g) = v j - s • (r⁻¹ • g)
      rw [hFr]
      module
    · rw [piece ⟨0, by norm_num⟩ 3 (r⁻¹ + s)
        (by change elapsed u (z 0) 3 ≤ r⁻¹ + s; rw [e3]; linarith [hs.1])
        (by change r⁻¹ + s ≤ elapsed u (z 0) 4; rw [e4]; linarith [hs.2])]
      change v j + (0 : ℝ) • E + (r⁻¹ + s - elapsed u (z 0) 3) • -(r⁻¹ • g) = v j - s • (r⁻¹ • g)
      rw [e3]
      module
  · have h1 : x ⟨1, by norm_num⟩ 0 = v j + E := by
      rw [piece ⟨1, by norm_num⟩ 0 0 (e0 1).le (by
        change (0 : ℝ) ≤ elapsed u (z 1) 1
        rw [hel, e0]
        change (0 : ℝ) ≤ 0 + (1 - 1) * r⁻¹
        simp), e0, sub_self, zero_smul, add_zero]
      change v j + ((1 - 1 : ℝ) • F + (1 : ℝ) • E) = v j + E
      module
    rw [h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bary_vertex_add hv, if_pos rfl, ← hg, tE.2.2.2, add_neg_cancel]
    · rw [bary_vertex_add hv, if_neg haj, tE.1, add_zero]
    · rw [bary_vertex_add hv, if_neg hbj, tE.2.1, zero_add]
      exact div_pos hS (add_pos hS hC)
    · rw [bary_vertex_add hv, if_neg hmj, tE.2.2.1, zero_add]
      exact div_pos hC (add_pos hS hC)

/-- A ray of twice the altitude through a vertex runs along the altitude and back. -/
private theorem vertex_ray_retrace (hv : AffineIndependent ℝ v) (hL : 0 < L) {y : Path}
    (hray : PeriodicRay v L y) {j : Fin 4} {t : ℝ} (hj : y t = v j)
    (hLj : L = 2 * altitude v j) :
    (∀ s ∈ Icc (0 : ℝ) (altitude v j),
        y (t + s) = v j - s • (‖grad v j‖⁻¹ • grad v j)) ∧
      ∀ s ∈ Icc (0 : ℝ) (altitude v j),
        y (t - s) = v j - s • (‖grad v j‖⁻¹ • grad v j) := by
  set g := grad v j with hg
  set h := altitude v j with hh
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv j)
  have hh0 : 0 < h := inv_pos.mpr hg0
  have hper := PeriodicRay.periodic hray
  have hlip := lipschitz_of_periodicRay hray
  have hdist (s u : ℝ) (hsu : s ≤ u) : dist (y s) (y u) ≤ u - s := by
    have h1 := hlip.dist_le_mul s u
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hsu)] at h1
  have hfoot : y (t + h) = v j - h • (‖g‖⁻¹ • g) := by
    obtain ⟨s0, hs0⟩ := exists_mem_faces_of_periodicRay hv hL hray j
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico hL s0 t
    rw [he, mem_faces] at hs0
    have h1 := bary_sub v j (v j) (y s)
    rw [bary_vertex v hv, if_pos rfl, hs0, sub_zero] at h1
    have hcs := real_inner_le_norm g (v j - y s)
    rw [← h1, ← dist_eq_norm] at hcs
    have hmin : h ≤ dist (v j) (y s) := by
      rw [hh, altitude, ← hg, ← one_div, div_le_iff₀ hg0]
      linarith
    have hfw := hdist t s hs.1
    have hbw := hdist s (t + L) hs.2.le
    rw [hj] at hfw
    rw [hper t, hj, dist_comm] at hbw
    have hst : s = t + h := by linarith only [hmin, hfw, hbw, hs.1, hs.2, hLj]
    have hd : ‖v j - y s‖ = h := by
      rw [← dist_eq_norm]
      linarith only [hmin, hfw, hst]
    have h0 : ‖(v j - y s) - h • (‖g‖⁻¹ • g)‖ ^ 2 = 0 := by
      have hhg : h = ‖g‖⁻¹ := rfl
      rw [norm_sub_sq_real, inner_smul_right, inner_smul_right, real_inner_comm, ← h1, norm_smul,
        norm_smul, hd, Real.norm_of_nonneg hh0.le, Real.norm_of_nonneg (inv_nonneg.mpr hg0.le),
        inv_mul_cancel₀ hg0.ne', hhg]
      ring
    have h2 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [← hst, ← sub_eq_zero.mp h2, sub_sub_cancel]
  have hback : y (t - h) = v j - h • (‖g‖⁻¹ • g) := by
    rw [← hfoot, ← hper (t - h), hLj]
    congr 1
    ring
  have hunit : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg0.le), inv_mul_cancel₀ hg0.ne']
  have hfar : dist (v j) (v j - h • (‖g‖⁻¹ • g)) = h := by
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, hunit, mul_one, Real.norm_of_nonneg hh0.le]
  have hfwd : ∀ s ∈ Icc (0 : ℝ) h, y (t + s) = v j - s • (‖g‖⁻¹ • g) := by
    intro s hs
    have h1 := eq_lineMap_of_dist hlip (a := t) (c := t + h)
      (by rw [hj, hfoot, hfar]; ring) (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [h1, hj, hfoot, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_sub_cancel_left,
      sub_sub_cancel_left, smul_neg, smul_smul, div_mul_cancel₀ _ hh0.ne']
    abel
  have hbwd : ∀ s ∈ Icc (0 : ℝ) h, y (t - s) = v j - s • (‖g‖⁻¹ • g) := by
    intro s hs
    have h1 := eq_lineMap_of_dist hlip (a := t - h) (c := t)
      (by rw [hj, hback, dist_comm, hfar]; ring) (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [h1, hj, hback, AffineMap.lineMap_apply_module', sub_sub_cancel,
      show t - s - (t - h) = h - s by ring, sub_sub_cancel]
    have h2 : (h - s) / h = 1 - s / h := by rw [sub_div, div_self hh0.ne']
    have h3 : s / h * h = s := div_mul_cancel₀ _ hh0.ne'
    have key (n : Point) : ((h - s) / h) • h • n + (v j - h • n) = v j - s • n := by
      rw [h2, sub_smul, one_smul, smul_smul, h3]
      abel
    exact key _
  exact ⟨hfwd, hbwd⟩

/-- An image angle of the wedge at a product vertex with altitude at most the width is `π / 3`,
and the two face gradients of the wedge have equal length. -/
private theorem wedge_angle (hv : AffineIndependent ℝ v) (hs : WaveShape v) {j a b m : Fin 4}
    (hmj : m ≠ j) (haj : a ≠ j) (hbj : b ≠ j) (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hsum : grad v j = -(grad v a + grad v b + grad v m))
    (hmav : ⟪grad v m, grad v a⟫ = 0) (hmbv : ⟪grad v m, grad v b⟫ = 0)
    (image : ImageAngle (dihedral v a b))
    (hwa : ‖grad v a + grad v j‖ ≤ ‖grad v j‖) (hwb : ‖grad v b + grad v j‖ ≤ ‖grad v j‖) :
    ‖grad v a‖ = ‖grad v b‖ ∧ ⟪grad v a, grad v b⟫ = -(‖grad v a‖ ^ 2 / 2) ∧
      ‖grad v j‖ ^ 2 = ‖grad v a‖ ^ 2 + ‖grad v m‖ ^ 2 := by
  set A := ‖grad v a‖ with hA
  set B := ‖grad v b‖ with hB
  set c := ‖grad v m‖ with hc
  set p := ⟪grad v a, grad v b⟫ with hp
  have hA0 : 0 < A := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv a)
  have hB0 : 0 < B := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv b)
  have hc0 : 0 < c := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  have haa : ⟪grad v a, grad v a⟫ = A ^ 2 := real_inner_self_eq_norm_sq _
  have hbb : ⟪grad v b, grad v b⟫ = B ^ 2 := real_inner_self_eq_norm_sq _
  have hmm : ⟪grad v m, grad v m⟫ = c ^ 2 := real_inner_self_eq_norm_sq _
  have hba : ⟪grad v b, grad v a⟫ = p := real_inner_comm _ _
  have ham : ⟪grad v a, grad v m⟫ = 0 := by rw [real_inner_comm, hmav]
  have hbm : ⟪grad v b, grad v m⟫ = 0 := by rw [real_inner_comm, hmbv]
  have hjj : ‖grad v j‖ ^ 2 = A ^ 2 + B ^ 2 + 2 * p + c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hsum, inner_neg_neg]
    simp only [inner_add_left, inner_add_right, haa, hbb, hmm, hba, ← hp, ham, hbm, hmav, hmbv]
    ring
  have hap : 0 ≤ A ^ 2 + 2 * p := by
    have h1 : ‖grad v a + grad v j‖ ^ 2 = B ^ 2 + c ^ 2 := by
      rw [show grad v a + grad v j = -(grad v b + grad v m) by rw [hsum]; abel,
        ← real_inner_self_eq_norm_sq, inner_neg_neg]
      simp only [inner_add_left, inner_add_right, hbb, hmm, hbm, hmbv]
      ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hwa) 2
    rw [h1, hjj] at h2
    linarith
  have hbp : 0 ≤ B ^ 2 + 2 * p := by
    have h1 : ‖grad v b + grad v j‖ ^ 2 = A ^ 2 + c ^ 2 := by
      rw [show grad v b + grad v j = -(grad v a + grad v m) by rw [hsum]; abel,
        ← real_inner_self_eq_norm_sq, inner_neg_neg]
      simp only [inner_add_left, inner_add_right, haa, hmm, ham, hmav]
      ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hwb) 2
    rw [h1, hjj] at h2
    linarith
  -- The image angle of the wedge is `π / 3` and the two gradients have equal length.
  have hcos : Real.cos (dihedral v a b) = -p / (A * B) := cos_dihedral_grad hv a b
  have hhalf : 1 / 2 ≤ -p / (A * B) := by
    rcases cos_of_imageAngle image (dihedral_mem_Ioo v hv a b hab).2 with h | h
    · rw [hcos, div_eq_zero_iff] at h
      have hp0 : p = 0 := by
        rcases h with h | h
        · linarith
        · exact absurd h (mul_pos hA0 hB0).ne'
      have four : Four m j a b := ⟨hmj, hma, hmb, haj.symm, hbj.symm, hab⟩
      exact absurd (hp.symm.trans hp0) (not_three_right_faces hv hs four hmav hmbv)
    · rwa [hcos] at h
  rw [le_div_iff₀ (mul_pos hA0 hB0)] at hhalf
  have hAB : A = B := by
    have h1 : B ≤ A := le_of_mul_le_mul_left (by nlinarith only [hhalf, hap]) hA0
    have h2 : A ≤ B := le_of_mul_le_mul_right (by nlinarith only [hhalf, hbp]) hB0
    exact le_antisymm h2 h1
  have hpA : p = -(A ^ 2 / 2) := by
    rw [← hAB] at hhalf
    nlinarith only [hhalf, hap]
  refine ⟨hAB, hpA, ?_⟩
  rw [hjj, hpA, ← hAB]
  ring

/-- No ray of a silent carrier visits a vertex. -/
theorem SilentCarrier.card_contactFaces_le_two {K : Set Path} (hK : SilentCarrier v L K)
    {y : Path} (hy : y ∈ K) (t : ℝ) : (contactFaces v (y t)).card ≤ 2 := by
  by_contra! hcard
  have hv := hK.independent
  have hL := hK.pos
  have hle := hK.le
  obtain ⟨j, hj⟩ := exists_vertex_of_three_le_card hv (show 3 ≤ (contactFaces v (y t)).card by
    omega)
  have hray : PeriodicRay v L y := carrier_subset hK.carrier hy
  obtain ⟨⟨m, a, b, hmj, haj, hbj, hma, hmb, hab, d1, d2⟩, hLj⟩ :=
    productVertex_and_period_eq_of_le_firstActive hv hK.shape hL hle hray ⟨t, hj⟩
  -- The shape is nondiametral, since a partition shape has no ray through a vertex.
  have hnd : NonDiametral v := by
    obtain ⟨l, hl, hold, hp⟩ := hK.shape
    cases l with
    | interior k => exact HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hold
    | triangle c => cases c with
      | false => exact False.elim hl
      | true => exact HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hold
    | pair c => cases c with
      | true => exact False.elim hl
      | false =>
        have h1 := hle.trans_lt (firstActive_lt_altitude_of_partition hv hold (hp rfl) j)
        rw [hLj] at h1
        exact absurd h1 (lt_irrefl _)
    | single c => exact False.elim hl
  have silent : ∀ {z : Path}, z ∈ K → PeriodicRay v L z → ∀ s, ¬ActiveContact v (z s) := by
    intro z hz hr s hact
    obtain ⟨S, hS, hc⟩ := exists_carried_of_activeContact hv hL hle hz hr
      (lipschitz_of_periodicRay hr) (fun i => exists_mem_faces_of_periodicRay hv hL hr i) hact
    exact hK.silent S hS hc
  have hbv (k : Fin 4) (hk : k ≠ j) : k ∈ faces v (v j) := by
    rw [mem_faces, bary_vertex v hv, if_neg hk]
  have image : ImageAngle (dihedral v a b) := by
    by_contra hna
    exact silent hy hray t (hj ▸ ⟨a, b, ⟨hab, hna⟩, hbv a haj, hbv b hbj⟩)
  have hcover : ∀ k : Fin 4, k = j ∨ k = a ∨ k = b ∨ k = m := by
    intro k
    omega
  have hsum : grad v j = -(grad v a + grad v b + grad v m) := by
    have h := grad_sum v
    have hu : (Finset.univ : Finset (Fin 4)) = {j, a, b, m} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcover k
    rw [hu, Finset.sum_insert (by simp [haj.symm, hbj.symm, hmj.symm]),
      Finset.sum_insert (by simp [hab, hma.symm]), Finset.sum_pair hmb.symm] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  have hortho (k : Fin 4) (hk : dihedral v m k = Real.pi / 2) : ⟪grad v m, grad v k⟫ = 0 := by
    have h1 := cos_dihedral_grad hv m k
    rw [hk, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff, neg_eq_zero] at h1
    refine h1.resolve_right (mul_pos ?_ ?_).ne'
    · exact norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
    · exact norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv k)
  have hmav : ⟪grad v m, grad v a⟫ = 0 := hortho a d1
  have hmbv : ⟪grad v m, grad v b⟫ = 0 := hortho b d2
  -- The altitude is at most the width.
  have hwidth : ∀ k : Fin 4, k ≠ j → ‖grad v k + grad v j‖ ≤ ‖grad v j‖ := by
    intro k hk
    have h1 := hle.trans (firstActive_le_two_mul_min_of_nonDiametral hv hnd)
    rw [hLj] at h1
    have h2 := WithTop.coe_le_coe.mp h1
    have h3 : altitude v j ≤ pairWidth v k j :=
      (show altitude v j ≤ width v by
        linarith [min_le_right (minAltitude v) (width v)]).trans (width_le_pair v k j hk)
    have h4 : 0 < altitude v j := inv_pos.mpr (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv j))
    have h5 : 0 < ‖grad v k + grad v j‖ := inv_pos.mp (h4.trans_le h3)
    exact (inv_le_inv₀ (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv j)) h5).mp h3
  obtain ⟨hAB, hpA, hjj⟩ := wedge_angle hv hK.shape hmj haj hbj hma hmb hab hsum hmav hmbv image
    (hwidth a haj) (hwidth b hbj)
  set A := ‖grad v a‖ with hA
  set c := ‖grad v m‖ with hc
  have hA0 : 0 < A := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv a)
  have hc0 : 0 < c := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)
  have haa : ⟪grad v a, grad v a⟫ = A ^ 2 := real_inner_self_eq_norm_sq _
  have hbb : ⟪grad v b, grad v b⟫ = A ^ 2 := by rw [real_inner_self_eq_norm_sq, ← hAB]
  have hmm : ⟪grad v m, grad v m⟫ = c ^ 2 := real_inner_self_eq_norm_sq _
  have hba : ⟪grad v b, grad v a⟫ = -(A ^ 2 / 2) := by rw [real_inner_comm, hpA]
  obtain ⟨x, hx, hxray, halt, hf1, hf2, _, _⟩ := exists_wedge_family hv (j := j) (a := a) (b := b)
    (m := m) hcover haj hbj hmj (S := A ^ 2) (C := c ^ 2) (by positivity) (by positivity) hsum haa
    hbb hpA hmm hmav hmbv
  -- The given ray is the retraced altitude, the member at parameter zero.
  set g := grad v j with hg
  set h := altitude v j with hh
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv j)
  have hh0 : 0 < h := inv_pos.mpr hg0
  have hper := PeriodicRay.periodic hray
  obtain ⟨hfwd, hbwd⟩ := vertex_ray_retrace hv hL hray hj hLj
  set Y : Icc (0 : ℝ) 1 → Path := fun l => shiftPath (x l) (h - t) with hY
  have hYapply (l : Icc (0 : ℝ) 1) (s : ℝ) : Y l s = x l (s + (h - t)) := rfl
  have hY0 : Y ⟨0, by norm_num⟩ = y := by
    have hp0 := PeriodicRay.periodic (hxray ⟨0, by norm_num⟩)
    have hev : Function.Periodic (fun s => Y ⟨0, by norm_num⟩ s - y s) L := by
      intro s
      simp only [hYapply]
      rw [hper s, add_right_comm, hLj, hp0 (s + (h - t))]
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨u, hu, he⟩ := hev.exists_mem_Ico hL s (t - h)
    refine sub_eq_zero.mp (he.trans (sub_eq_zero.mpr ?_))
    rw [hYapply]
    rcases le_total t u with htu | htu
    · have hs : u - t ∈ Icc (0 : ℝ) h :=
        ⟨by linarith, by linarith only [hu.2, hLj]⟩
      rw [show u + (h - t) = h + (u - t) by ring, (halt _ hs).2, ← hfwd _ hs, add_sub_cancel]
    · have hs : t - u ∈ Icc (0 : ℝ) h := ⟨by linarith, by linarith [hu.1]⟩
      rw [show u + (h - t) = h - (t - u) by ring, (halt _ hs).1, ← hbwd _ hs, sub_sub_cancel]
  have hYray (l : Icc (0 : ℝ) 1) : PeriodicRay v L (Y l) := by
    have h1 := hxray l
    rw [← hLj] at h1
    exact (periodicRayTimeSymmetry v L (x l) h1).1 (h - t)
  have hYc : Continuous Y := by
    refine ContinuousMap.continuous_of_continuous_uncurry Y ?_
    have h1 : Continuous fun q : Icc (0 : ℝ) 1 × ℝ => x q.1 (q.2 + (h - t)) :=
      continuous_eval.comp ((hx.comp continuous_fst).prodMk (continuous_snd.add continuous_const))
    exact h1
  have hsub : range Y ⊆ connectedComponentIn (rays v L) y :=
    (isPreconnected_range hYc).subset_connectedComponentIn ⟨_, hY0⟩ (range_subset_iff.mpr hYray)
  have hY1 : Y ⟨1, by norm_num⟩ ∈ K := by
    have h1 := hsub (mem_range_self ⟨1, by norm_num⟩)
    obtain ⟨w, _, hw⟩ := hK.carrier
    rw [← hw] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl (connectedComponentIn_eq hy ▸ h1)
    · exact Or.inr (connectedComponentIn_eq hy ▸ h1)
  have hend : Y ⟨1, by norm_num⟩ (t - h) = x ⟨1, by norm_num⟩ 0 := by
    rw [hYapply]
    congr 1
    ring
  -- The member at parameter one passes through an active edge of the opposite face.
  refine silent hY1 (hYray _) (t - h) ?_
  rw [hend]
  have hja : ActiveEdge v j a := by
    refine ⟨haj.symm, fun himg => ?_⟩
    have hgA : ⟪g, grad v a⟫ = -(A ^ 2 / 2) := by
      rw [hsum]
      simp only [inner_neg_left, inner_add_left, haa, hba, hmav]
      ring
    have hcj : Real.cos (dihedral v j a) = A / (2 * ‖g‖) := by
      rw [cos_dihedral_grad hv j a, ← hg, ← hA, hgA, neg_neg]
      field_simp
    have hAg : A < ‖g‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [hjj]
      nlinarith only [pow_pos hc0 2]
    have hlt : A / (2 * ‖g‖) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hpos : 0 < A / (2 * ‖g‖) := by positivity
    rcases cos_of_imageAngle himg (dihedral_mem_Ioo v hv j a haj.symm).2 with h1 | h1
    · rw [hcj] at h1
      exact hpos.ne' h1
    · rw [hcj] at h1
      exact absurd (h1.trans_lt hlt) (lt_irrefl _)
  exact ⟨j, a, hja, mem_faces.mpr hf1, mem_faces.mpr hf2⟩

/-- In silent carriers all rays near a ray with the image law follow the image law. -/
theorem imageLawOpen : ImageLawOpen :=
  imageLawOpen_of_vertex_rays fun _ _ _ hK _ hy _ ⟨t, ht⟩ =>
    absurd (hK.card_contactFaces_le_two hy t) (by omega)

end HearingTetrahedra.Wave.ImageEvaluation
