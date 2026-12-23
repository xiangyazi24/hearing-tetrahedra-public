import HearingTetrahedra.FirstActive.NonDiametral

/-!
# Relabeling tetrahedra and the uniform first-active bound

Face relabeling preserves barycentric coordinates, physical normals, active contacts, and the
first active minimum.  Together with attainment of the least altitude, this proves that
nondiametral shapes have first active time at most twice `min(h_min,w)`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram CumulativeOrders
open InnerProductGeometry WithLp
open scoped RealInnerProductSpace BigOperators

/-- Evaluation of a barycentric coordinate on an affine combination. -/
theorem bary_eval_combination (v : Face → Point) (hv : AffineIndependent ℝ v)
    (i : Face) {w : Face → ℝ} (hw : ∑ j, w j = 1) :
    bary v i (Finset.univ.affineCombination ℝ v w) = w i := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have eval (j : Face) :
      ⟪grad v i, v j⟫ = (if i = j then 1 else 0) - bary v i 0 := by
    rw [← bary_vertex v hv, bary_sub, sub_zero]
  have h := bary_sub v i (∑ j, w j • v j) 0
  rw [sub_zero, inner_sum] at h
  have delta : (∑ j, w j * (if i = j then 1 else 0)) = w i := by
    simp [mul_ite]
  simp only [real_inner_smul_right, eval, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw, one_mul, delta] at h
  linarith only [h]

/-- Barycentric coordinates are transported by the corresponding face
permutation. -/
theorem bary_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i : Face) (x : Point) :
    bary (v ∘ σ) i x = bary v (σ i) x := by
  have hv' : AffineIndependent ℝ (v ∘ σ) := hv.comp_embedding σ.toEmbedding
  let w : Face → ℝ := fun j => bary v j x
  have hrec := bary_reconstruct hv x
  have hmap := Finset.univ.affineCombination_map σ.toEmbedding w v
  rw [Finset.map_univ_equiv] at hmap
  have hx : Finset.univ.affineCombination ℝ (v ∘ σ) (w ∘ σ) = x :=
    hmap ▸ hrec
  have hsum : ∑ j, (w ∘ σ) j = 1 := by
    simpa only [Function.comp_apply] using (Equiv.sum_comp σ w).trans (bary_sum v x)
  have heval := bary_eval_combination (v ∘ σ) hv' i hsum
  rw [hx] at heval
  exact heval

/-- Gradients of barycentric coordinates are transported by relabeling. -/
theorem grad_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i : Face) :
    grad (v ∘ σ) i = grad v (σ i) := by
  apply ext_inner_right ℝ
  intro x
  have h := bary_sub (v ∘ σ) i x 0
  rw [bary_permute v hv σ, bary_permute v hv σ, sub_zero, bary_sub] at h
  simpa only [sub_zero] using h.symm

/-- Membership in a closed face is transported by relabeling. -/
theorem faces_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i : Face) (x : Point) :
    i ∈ faces (v ∘ σ) x ↔ σ i ∈ faces v x := by
  simp only [mem_faces, bary_permute v hv σ]

/-- Nonnegative barycentric coordinates are transported by relabeling. -/
theorem inside_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (x : Point) :
    Inside (v ∘ σ) x ↔ Inside v x := by
  constructor
  · intro h i
    have hi := h (σ.symm i)
    rw [bary_permute v hv σ, σ.apply_symm_apply] at hi
    exact hi
  · intro h i
    rw [bary_permute v hv σ]
    exact h (σ i)

/-- Interior dihedral angles are transported by relabeling. -/
theorem dihedral_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i j : Face) :
    dihedral (v ∘ σ) i j = dihedral v (σ i) (σ j) := by
  have hv' : AffineIndependent ℝ (v ∘ σ) := hv.comp_embedding σ.toEmbedding
  rw [dihedral_eq_pi_sub_angle_grad hv', dihedral_eq_pi_sub_angle_grad hv,
    grad_permute v hv σ, grad_permute v hv σ]

/-- Altitudes are transported by relabeling. -/
theorem altitude_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i : Face) :
    altitude (v ∘ σ) i = altitude v (σ i) := by
  simp only [altitude, grad_permute v hv σ]

/-- Opposite-edge widths are transported by relabeling. -/
theorem pairWidth_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i j : Face) :
    pairWidth (v ∘ σ) i j = pairWidth v (σ i) (σ j) := by
  simp only [pairWidth, grad_permute v hv σ]

/-- The defining minimum of opposite-edge widths is attained at one pair. -/
theorem exists_pair_eq_width (v : Face → Point) :
    ∃ i j : Face, i ≠ j ∧ width v = pairWidth v i j := by
  let P (s : ℝ) : Prop := ∃ i j : Face, i ≠ j ∧ s = pairWidth v i j
  have hpair (i j : Face) (hij : i ≠ j) : P (pairWidth v i j) := ⟨i, j, hij, rfl⟩
  have hmin {a b : ℝ} (ha : P a) (hb : P b) : P (min a b) := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  show P (width v)
  exact hmin (hpair 0 1 (by decide)) (hmin (hpair 0 2 (by decide))
    (hmin (hpair 0 3 (by decide)) (hmin (hpair 1 2 (by decide))
      (hmin (hpair 1 3 (by decide)) (hpair 2 3 (by decide))))))

/-- The least opposite-edge width is transported by relabeling. -/
theorem width_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : width (v ∘ σ) = width v := by
  apply le_antisymm
  · obtain ⟨a, b, hab, hmin⟩ := exists_pair_eq_width v
    rw [hmin]
    have hle := width_le_pair (v ∘ σ) (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab)
    simpa only [pairWidth_permute v hv σ, σ.apply_symm_apply] using hle
  · obtain ⟨a, b, hab, hmin⟩ := exists_pair_eq_width (v ∘ σ)
    rw [hmin, pairWidth_permute v hv σ]
    exact width_le_pair v (σ a) (σ b) (σ.injective.ne hab)

/-- The least altitude is transported by relabeling. -/
theorem minAltitude_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : minAltitude (v ∘ σ) = minAltitude v := by
  have h := Finset.inf'_comp_eq_image (s := (Finset.univ : Finset Face))
    (f := σ) (g := altitude v) Finset.univ_nonempty
  simpa only [minAltitude, altitude_permute v hv σ, Function.comp_apply,
    Finset.image_univ_equiv σ] using h

/-- Active edges are transported by relabeling. -/
theorem activeEdge_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (i j : Face) :
    ActiveEdge (v ∘ σ) i j ↔ ActiveEdge v (σ i) (σ j) := by
  simp only [ActiveEdge, dihedral_permute v hv σ, σ.injective.ne_iff]

/-- Active contacts are transported by relabeling. -/
theorem activeContact_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (x : Point) :
    ActiveContact (v ∘ σ) x ↔ ActiveContact v x := by
  constructor
  · rintro ⟨i, j, hact, hi, hj⟩
    exact ⟨σ i, σ j, (activeEdge_permute v hv σ i j).mp hact,
      (faces_permute v hv σ i x).mp hi, (faces_permute v hv σ j x).mp hj⟩
  · rintro ⟨i, j, hact, hi, hj⟩
    refine ⟨σ.symm i, σ.symm j, ?_, ?_, ?_⟩
    · apply (activeEdge_permute v hv σ (σ.symm i) (σ.symm j)).mpr
      simpa only [σ.apply_symm_apply] using hact
    · apply (faces_permute v hv σ (σ.symm i) x).mpr
      simpa only [σ.apply_symm_apply] using hi
    · apply (faces_permute v hv σ (σ.symm j) x).mpr
      simpa only [σ.apply_symm_apply] using hj

/-- Admissible active triangles are transported by relabeling. -/
theorem feasibleTriangle_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (t : Triple) :
    FeasibleTriangle (v ∘ σ) t ↔ FeasibleTriangle v t := by
  rcases t with ⟨X, Y, Z⟩
  constructor
  · rintro ⟨hx, hy, hz, hact, hall⟩
    refine ⟨(inside_permute v hv σ X).mp hx, (inside_permute v hv σ Y).mp hy,
      (inside_permute v hv σ Z).mp hz, (activeContact_permute v hv σ X).mp hact, ?_⟩
    intro i
    have hi := hall (σ.symm i)
    rcases hi with hi | hi | hi
    · apply Or.inl
      have hf := (faces_permute v hv σ (σ.symm i) X).mp hi
      simpa only [σ.apply_symm_apply] using hf
    · apply Or.inr (Or.inl ?_)
      have hf := (faces_permute v hv σ (σ.symm i) Y).mp hi
      simpa only [σ.apply_symm_apply] using hf
    · apply Or.inr (Or.inr ?_)
      have hf := (faces_permute v hv σ (σ.symm i) Z).mp hi
      simpa only [σ.apply_symm_apply] using hf
  · rintro ⟨hx, hy, hz, hact, hall⟩
    refine ⟨(inside_permute v hv σ X).mpr hx, (inside_permute v hv σ Y).mpr hy,
      (inside_permute v hv σ Z).mpr hz, (activeContact_permute v hv σ X).mpr hact, ?_⟩
    intro i
    have hi := hall (σ i)
    rcases hi with hi | hi | hi
    · exact Or.inl ((faces_permute v hv σ i X).mpr hi)
    · exact Or.inr (Or.inl ((faces_permute v hv σ i Y).mpr hi))
    · exact Or.inr (Or.inr ((faces_permute v hv σ i Z).mpr hi))

/-- The first active minimum is independent of the face labeling. -/
theorem firstActive_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) : firstActive (v ∘ σ) = firstActive v := by
  have hset : {t | FeasibleTriangle (v ∘ σ) t} = {t | FeasibleTriangle v t} := by
    ext t
    exact feasibleTriangle_permute v hv σ t
  by_cases hn : {t | FeasibleTriangle (v ∘ σ) t}.Nonempty
  · have hn' : {t | FeasibleTriangle v t}.Nonempty := hset ▸ hn
    rw [firstActive, firstActive, if_pos hn, if_pos hn', hset]
  · have hn' : ¬ {t | FeasibleTriangle v t}.Nonempty := by
      simpa only [hset] using hn
    rw [firstActive, firstActive, if_neg hn, if_neg hn']

/-- Nondiametral shape data is independent of the face labeling. -/
theorem nonDiametral_permute (v : Face → Point) (hv : AffineIndependent ℝ v)
    (ρ : Equiv.Perm Face) : NonDiametral (v ∘ ρ) ↔ NonDiametral v := by
  constructor
  · intro h σ
    simpa only [outwardGradient, grad_permute v hv ρ, Function.comp_apply,
      Equiv.trans_apply, ρ.apply_symm_apply] using h (σ.trans ρ.symm)
  · intro h σ
    simpa only [outwardGradient, grad_permute v hv ρ, Function.comp_apply,
      Equiv.trans_apply] using h (σ.trans ρ)

/-- The minimum altitude is attained at some face label. -/
theorem exists_altitude_eq_minAltitude (v : Face → Point) :
    ∃ i : Face, altitude v i = minAltitude v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset Face)
    (altitude v) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  change altitude v i = Finset.univ.inf' Finset.univ_nonempty (altitude v)
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty (altitude v)
    (fun j _ => hi j (Finset.mem_univ j))) (Finset.inf'_le _ (Finset.mem_univ i))

end HearingTetrahedra.FirstActive
