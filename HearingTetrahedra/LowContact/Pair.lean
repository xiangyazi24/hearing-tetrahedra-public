import HearingTetrahedra.LowContact.Triple

/-!
# The finite inverse with two sphere contacts

With two contacts the largest ball has a diameter which is either the common resultant of two
complementary pairs or a single area vector.  For two pairs, the unordered pair of openings and
bisector constants determines all lengths.  For a singleton, one nearest wall of the strict
chamber, with its distance `d`, the offset `R₀` and slope `K` of the residue profile, and the
opening of the other two faces, determines all lengths once the surface area is known.  The
relation `R₀²/d² + K² = 1` holds for two pairs and fails for a singleton, so the two geometries
do not mix.
-/

noncomputable section

namespace HearingTetrahedra.LowContact

open TetraGram CumulativeOrders ContactTypes WithLp InnerProductGeometry HeatPairs
open scoped RealInnerProductSpace

/-- The Gram minor of two vectors, the squared area of their parallelogram. -/
def minor (a b : Point) : ℝ := ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2

/-- The Gram minor of two distinct area vectors is positive. -/
theorem minor_steps_pos {v : Face → Point} (hv : AffineIndependent ℝ v) {i j : Face}
    (hij : i ≠ j) : 0 < minor (steps v i) (steps v j) := minor_pos hv hij

/-- The unordered pair of openings and bisector constants of two
complementary pairs. -/
def profileKey (v : Face → Point) (σ : Equiv.Perm Face) : Sym2 (ℝ × ℝ) :=
  s((reciprocalOpening (steps v (σ 0)) (steps v (σ 1)),
      bisectorConstant (steps v (σ 0)) (steps v (σ 1))),
    (reciprocalOpening (steps v (σ 2)) (steps v (σ 3)),
      bisectorConstant (steps v (σ 2)) (steps v (σ 3))))

/-- The data of the residue profile on a nearest wall. -/
@[ext]
structure WallKey where
  /-- The distance `d` of the wall from the origin of the transverse plane. -/
  distance : ℝ
  /-- The square of the offset `R₀` of the residue profile. -/
  offsetSq : ℝ
  /-- The square of the slope `K` of the residue profile. -/
  slopeSq : ℝ
  /-- The reciprocal opening of the pair in the residue. -/
  nu : ℝ

/-- The distance of the walls of a pair with a positive dot, in units of its resultant. -/
def pairWall (a b : Point) : ℝ := ⟪a, b⟫ / √(minor a b)

/-- The distance of the wall of the face vector `b` next to the singleton `a`,
in units of the singleton. -/
def singletonWall (a b : Point) : ℝ := -excess a b / √(minor a b)

/-- The axial slope of the face vector `b` next to the singleton `a`. -/
def axialSlope (a b : Point) : ℝ := -⟪a, b⟫ / √(minor a b)

/-- The wall key of two complementary pairs at the walls of the pair `σ 0, σ 1`. -/
def pairWallKey (v : Face → Point) (σ : Equiv.Perm Face) : WallKey where
  distance := pairWall (steps v (σ 0)) (steps v (σ 1))
  offsetSq := pairWall (steps v (σ 0)) (steps v (σ 1)) ^ 2 *
    skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  slopeSq := 1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  nu := reciprocalOpening (steps v (σ 2)) (steps v (σ 3))

/-- The wall key of the singleton `σ 0` at the wall of its neighbor `σ 1`. -/
def singletonWallKey (v : Face → Point) (σ : Equiv.Perm Face) : WallKey where
  distance := singletonWall (steps v (σ 0)) (steps v (σ 1))
  offsetSq := axialSlope (steps v (σ 0)) (steps v (σ 1)) ^ 2 *
    skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  slopeSq :=
    (1 - skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))) *
      (1 + axialSlope (steps v (σ 0)) (steps v (σ 1)) ^ 2) /
        (1 + singletonWall (steps v (σ 0)) (steps v (σ 1)) ^ 2)
  nu := reciprocalOpening (steps v (σ 2)) (steps v (σ 3))

/-- A labelling of a two-contact diameter by two complementary pairs. -/
structure PairChart (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The first pair has its intermediate points strictly inside. -/
  first : 0 < ⟪steps v (σ 0), steps v (σ 1)⟫
  /-- The second pair has its intermediate points strictly inside. -/
  second : 0 < ⟪steps v (σ 2), steps v (σ 3)⟫

/-- Labelling whose first pair carries a nearest wall. -/
def PairChart.Nearest (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  PairChart v σ ∧ pairWall (steps v (σ 0)) (steps v (σ 1)) ≤
    pairWall (steps v (σ 2)) (steps v (σ 3))

/-- A labelling of a two-contact diameter by the singleton `σ 0`. -/
def SingletonChart (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) < 0

/-- Labelling of a singleton diameter whose face `σ 1` carries a nearest wall. -/
def SingletonChart.Nearest (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  SingletonChart v σ ∧ ∀ i : Fin 3, singletonWall (steps v (σ 0)) (steps v (σ 1)) ≤
    singletonWall (steps v (σ 0)) (steps v (σ i.succ))

/-- **Two complementary pairs.** A common unordered profile key, radius, volume,
and edge heat coefficient give an ambient isometry. -/
theorem congruent_of_profileKey {v w : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face}
    (P : PairChart v σ) (Q : PairChart w τ) (hK : profileKey v σ = profileKey w τ)
    (hR : rawMaximum v = rawMaximum w) (hV : volume v = volume w)
    (hE : heatEdge v = heatEdge w) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  have main (τ : Equiv.Perm Face) (Q : PairChart w τ)
      (h₁ : (reciprocalOpening (steps v (σ 0)) (steps v (σ 1)),
          bisectorConstant (steps v (σ 0)) (steps v (σ 1))) =
        (reciprocalOpening (steps w (τ 0)) (steps w (τ 1)),
          bisectorConstant (steps w (τ 0)) (steps w (τ 1))))
      (h₂ : (reciprocalOpening (steps v (σ 2)) (steps v (σ 3)),
          bisectorConstant (steps v (σ 2)) (steps v (σ 3))) =
        (reciprocalOpening (steps w (τ 2)) (steps w (τ 3)),
          bisectorConstant (steps w (τ 2)) (steps w (τ 3)))) :
      ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
    obtain ⟨n₁, c₁⟩ := Prod.mk.inj h₁
    obtain ⟨n₂, c₂⟩ := Prod.mk.inj h₂
    have hA : ‖steps v (σ 0) + steps v (σ 1)‖ = ‖steps w (τ 0) + steps w (τ 1)‖ := by
      rw [← rawMaximum_of_pair hv σ P.first.le P.second.le,
        ← rawMaximum_of_pair hw τ Q.first.le Q.second.le, hR]
    have ne (ρ : Equiv.Perm Face) {i j : Face} (h : i ≠ j) : ρ i ≠ ρ j := ρ.injective.ne h
    have m := steps_angle_mem hv (ne σ (by decide : (0 : Face) ≠ 1))
    have m' := steps_angle_mem hw (ne τ (by decide : (0 : Face) ≠ 1))
    have n := steps_angle_mem hv (ne σ (by decide : (2 : Face) ≠ 3))
    have h01 := samePair_of_bisector P.first Q.first m.1 hA n₁ c₁
    have h23 := samePair_of_bisector P.second Q.second n.1
      (by rw [resultant_norm, resultant_norm, hA]) n₂ c₂
    refine congruent_of_pairs hv hw hV hE σ τ h01 h23 ?_
    rw [← cos_angle_mul_norm_mul_norm, ← cos_angle_mul_norm_mul_norm,
      angle_eq_of_reciprocalOpening m.2 m'.2 n₁]
    rcases h01 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    ring
  rcases Sym2.eq_iff.mp hK with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact main τ Q h₁ h₂
  · let ρ : Equiv.Perm Face := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    exact main (ρ.trans τ) ⟨Q.second, Q.first⟩ h₁ h₂

/-- The two numbers of a wall next to the singleton are ordered and positive. -/
private theorem singleton_slopes {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : SingletonChart v σ) :
    0 < singletonWall (steps v (σ 0)) (steps v (σ 1)) ∧
      singletonWall (steps v (σ 0)) (steps v (σ 1)) <
        axialSlope (steps v (σ 0)) (steps v (σ 1)) := by
  have hm := Real.sqrt_pos.mpr (minor_steps_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1)))
  have he : excess (steps v (σ 0)) (steps v (σ 1)) < 0 := h 0
  refine ⟨div_pos (neg_pos.mpr he) hm, div_lt_div_of_pos_right ?_ hm⟩
  have := pow_pos (norm_pos_iff.mpr (steps_ne_zero hv (σ 1))) 2
  unfold excess
  linarith

/-- **No mixed comparison.** Two complementary pairs satisfy `R₀²/d² + K² = 1`
at a wall, while a singleton has a strictly larger value. -/
theorem pairWallKey_ne_singletonWallKey {v w : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face}
    (P : PairChart v σ) (Q : SingletonChart w τ) : pairWallKey v σ ≠ singletonWallKey w τ := by
  intro h
  have hm := Real.sqrt_pos.mpr (minor_steps_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1)))
  have hd0 : 0 < pairWall (steps v (σ 0)) (steps v (σ 1)) := div_pos P.first hm
  obtain ⟨hq, hk⟩ := singleton_slopes hw Q
  have e1 := congrArg WallKey.distance h
  have e2 := congrArg WallKey.offsetSq h
  have e3 := congrArg WallKey.slopeSq h
  simp only [pairWallKey, singletonWallKey] at e1 e2 e3
  have c0 := skewCosSq_nonneg (steps w (τ 0)) (steps w (τ 1)) (steps w (τ 2)) (steps w (τ 3))
  have c1 := skewCosSq_le_one (steps w (τ 0)) (steps w (τ 1)) (steps w (τ 2)) (steps w (τ 3))
  rw [e1] at e2
  generalize skewCosSq (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)) = b at e2 e3
  generalize skewCosSq (steps w (τ 0)) (steps w (τ 1)) (steps w (τ 2)) (steps w (τ 3)) = c at *
  generalize singletonWall (steps w (τ 0)) (steps w (τ 1)) = d at *
  generalize axialSlope (steps w (τ 0)) (steps w (τ 1)) = k at *
  have hdk : d ^ 2 < k ^ 2 := pow_lt_pow_left₀ hk hq.le (by decide)
  have hd : 0 < d ^ 2 := pow_pos hq 2
  rw [eq_div_iff (by positivity : (1 + d ^ 2 : ℝ) ≠ 0)] at e3
  -- Eliminating `b` leaves a strictly positive multiple of `k² - d²`.
  have hz : (k ^ 2 - d ^ 2) * (c + d ^ 2) = 0 := by
    linear_combination (-(1 + d ^ 2)) * e2 - d ^ 2 * e3
  exact (mul_pos (sub_pos.mpr hdk) (by linarith)).ne' hz

/-- The residue data on a wall determine the squared axial slope. -/
theorem slopeSq_unique {s s' p q : ℝ} (hs : 0 < s) (hs' : 0 < s') (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p / s + q / (1 + s) = 1) (h' : p / s' + q / (1 + s') = 1) : s = s' := by
  have a : 0 < 1 + s := by linarith
  have a' : 0 < 1 + s' := by linarith
  have hz : (s' - s) * (p / (s * s') + q / ((1 + s) * (1 + s'))) = 0 := by
    have e : (s' - s) * (p / (s * s') + q / ((1 + s) * (1 + s'))) =
        (p / s + q / (1 + s)) - (p / s' + q / (1 + s')) := by
      field_simp
      ring
    rw [e, h, h', sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith
  · exfalso
    have h1 : 0 ≤ p / (s * s') := by positivity
    have h2 : 0 ≤ q / ((1 + s) * (1 + s')) := by positivity
    have p0 : p = 0 := by
      have := (div_eq_zero_iff.mp (by linarith : p / (s * s') = 0))
      exact this.resolve_right (mul_pos hs hs').ne'
    have q0 : q = 0 := by
      have := (div_eq_zero_iff.mp (by linarith : q / ((1 + s) * (1 + s')) = 0))
      exact this.resolve_right (mul_pos a a').ne'
    rw [p0, q0] at h
    norm_num at h

/-- The residue identity `R₀²/k² + K²(1 + d²)/(1 + k²) = 1` at a singleton wall. -/
private theorem residue_identity {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : SingletonChart v σ) :
    (singletonWallKey v σ).offsetSq / axialSlope (steps v (σ 0)) (steps v (σ 1)) ^ 2 +
      (singletonWallKey v σ).slopeSq * (1 + (singletonWallKey v σ).distance ^ 2) /
        (1 + axialSlope (steps v (σ 0)) (steps v (σ 1)) ^ 2) = 1 := by
  obtain ⟨hq, hk⟩ := singleton_slopes hv h
  have hk0 := hq.trans hk
  simp only [singletonWallKey]
  field_simp
  ring

/-- The residue data are nonnegative. -/
private theorem residue_nonneg (v : Face → Point) (σ : Equiv.Perm Face) :
    0 ≤ (singletonWallKey v σ).offsetSq ∧ 0 ≤ (singletonWallKey v σ).slopeSq := by
  have c0 := skewCosSq_nonneg (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3))
  have c1 := sub_nonneg.mpr
    (skewCosSq_le_one (steps v (σ 0)) (steps v (σ 1)) (steps v (σ 2)) (steps v (σ 3)))
  constructor
  · exact mul_nonneg (sq_nonneg _) c0
  · exact div_nonneg (mul_nonneg c1 (by positivity)) (by positivity)

/-- The singleton length, the wall distance, and the axial slope determine the
neighbor: with `g` the square root of the Gram minor, `g (1 + k²) = L² (k - d)`. -/
private theorem neighbor_of_slopes {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    let L := ‖steps v (σ 0)‖
    let d := singletonWall (steps v (σ 0)) (steps v (σ 1))
    let k := axialSlope (steps v (σ 0)) (steps v (σ 1))
    let g := L ^ 2 * (k - d) / (1 + k ^ 2)
    ⟪steps v (σ 0), steps v (σ 1)⟫ = -(k * g) ∧ ‖steps v (σ 1)‖ ^ 2 = (k - d) * g := by
  intro L d k g
  have hm := minor_steps_pos hv (σ.injective.ne (by decide : (0 : Face) ≠ 1))
  have hg := Real.sqrt_pos.mpr hm
  have hsq : √(minor (steps v (σ 0)) (steps v (σ 1))) ^ 2 = _ := Real.sq_sqrt hm.le
  obtain ⟨m, hmdef⟩ : ∃ m, m = √(minor (steps v (σ 0)) (steps v (σ 1))) := ⟨_, rfl⟩
  rw [← hmdef] at hg hsq
  have hk : k * m = -⟪steps v (σ 0), steps v (σ 1)⟫ := by
    rw [hmdef] at hg ⊢
    exact div_mul_cancel₀ _ hg.ne'
  have hd : d * m = -(‖steps v (σ 1)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 1)⟫) := by
    rw [hmdef] at hg ⊢
    exact div_mul_cancel₀ _ hg.ne'
  have hn : ‖steps v (σ 1)‖ ^ 2 = (k - d) * m := by linarith
  have hi : ⟪steps v (σ 0), steps v (σ 1)⟫ = -(k * m) := by linarith
  have hmg : m = g := by
    apply (eq_div_iff (by positivity : (1 + k ^ 2 : ℝ) ≠ 0)).mpr
    apply mul_left_cancel₀ hg.ne'
    unfold minor at hsq
    rw [hn, hi] at hsq
    linear_combination hsq
  rw [← hmg]
  exact ⟨hi, hn⟩

/-- **A singleton diameter.** A common wall key, radius, surface area, volume, and
edge heat coefficient give an ambient isometry. -/
theorem congruent_of_singletonWallKey {v w : Face → Point}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face}
    (P : SingletonChart v σ) (Q : SingletonChart w τ)
    (hK : singletonWallKey v σ = singletonWallKey w τ)
    (hR : rawMaximum v = rawMaximum w) (hS : surfaceArea v = surfaceArea w)
    (hV : volume v = volume w) (hE : heatEdge v = heatEdge w) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) := by
  obtain ⟨p1, p2⟩ := singleton_slopes hv P
  obtain ⟨q1, q2⟩ := singleton_slopes hw Q
  have hL : ‖steps v (σ 0)‖ = ‖steps w (τ 0)‖ := by
    rw [← rawMaximum_of_singleton hv σ fun i => (P i).le,
      ← rawMaximum_of_singleton hw τ fun i => (Q i).le, hR]
  have hd : singletonWall (steps v (σ 0)) (steps v (σ 1)) =
      singletonWall (steps w (τ 0)) (steps w (τ 1)) := congrArg WallKey.distance hK
  have hν : reciprocalOpening (steps v (σ 2)) (steps v (σ 3)) =
      reciprocalOpening (steps w (τ 2)) (steps w (τ 3)) := congrArg WallKey.nu hK
  have hk : axialSlope (steps v (σ 0)) (steps v (σ 1)) =
      axialSlope (steps w (τ 0)) (steps w (τ 1)) := by
    have r := residue_identity hv P
    have r' := residue_identity hw Q
    rw [← hK] at r'
    obtain ⟨n1, n2⟩ := residue_nonneg v σ
    have h := slopeSq_unique (pow_pos (p1.trans p2) 2) (pow_pos (q1.trans q2) 2) n1
      (mul_nonneg n2 (by positivity)) r r'
    exact (sq_eq_sq₀ (p1.trans p2).le (q1.trans q2).le).mp h
  obtain ⟨i1, n1⟩ := neighbor_of_slopes hv σ
  obtain ⟨i2, n2⟩ := neighbor_of_slopes hw τ
  rw [hL, hd, hk] at i1 n1
  have hin : ⟪steps v (σ 0), steps v (σ 1)⟫ = ⟪steps w (τ 0), steps w (τ 1)⟫ := i1.trans i2.symm
  have hN : ‖steps v (σ 1)‖ = ‖steps w (τ 1)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (n1.trans n2.symm)
  have hA : ‖steps v (σ 0) + steps v (σ 1)‖ = ‖steps w (τ 0) + steps w (τ 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, norm_add_sq_real, hL, hN, hin]
  have m := steps_angle_mem hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
  have m' := steps_angle_mem hw (τ.injective.ne (by decide : (2 : Face) ≠ 3))
  have h23 := samePair_of_sum_angle hv (σ.injective.ne (by decide : (2 : Face) ≠ 3))
    (angle_eq_of_reciprocalOpening m.2 m'.2 hν)
    (by linarith [steps_norm_sum v σ, steps_norm_sum w τ])
    (by rw [resultant_norm, resultant_norm, hA])
  exact congruent_of_pairs hv hw hV hE σ τ (Or.inl ⟨hL, hN⟩) h23 hin

end HearingTetrahedra.LowContact
