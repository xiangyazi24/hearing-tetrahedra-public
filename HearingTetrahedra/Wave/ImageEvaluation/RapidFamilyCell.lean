import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyLocal
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyWeights
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover

/-!
# Cells of rays without the image law

A cell of a ray records a subdivision of one period into passages with their reflection groups,
such that no element of the group of the first passage continues the ray straight. A finite family
of cells with radii gives weights that keep the marks near the places of the cells.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- A subdivision of one period of a ray into passages with reflection groups, such that the ray
is not continued straight through the first passage by any element of its group. -/
structure DecayCell (v : Fin 4 → Point) (L : ℝ) (y : Path) where
  /-- The number of passages, less two. -/
  size : ℕ
  /-- The times that bound the passages. -/
  τ : Fin (size + 3) → ℝ
  /-- The last time is one period after the first. -/
  period : τ (Fin.last (size + 2)) = τ 0 + L
  /-- The first time is not negative. -/
  start_nonneg : 0 ≤ τ 0
  /-- The first time is at most one period. -/
  start_le : τ 0 ≤ L
  /-- The margin of all open conditions. -/
  margin : ℝ
  /-- The margin is positive. -/
  margin_pos : 0 < margin
  /-- The passages are longer than the margin. -/
  gap : ∀ i : Fin (size + 2), margin ≤ τ i.succ - τ i.castSucc
  /-- The faces that a passage may meet. -/
  faces : Fin (size + 2) → Set Face
  /-- The reflection group of a passage. -/
  group : Fin (size + 2) → ImageGroup
  /-- The chamber of the group. -/
  chamber : Fin (size + 2) → TopologicalSpace.Opens Point
  /-- The placement of the group. -/
  place : Fin (size + 2) → Point ≃ᵃⁱ[ℝ] Point
  /-- The chambers are fundamental domains whose walls are mirrors. -/
  isChamber : ∀ i, IsChamber (group i) (chamber i)
  /-- The placed chamber agrees with the tetrahedron off the other faces. -/
  agree : ∀ i, (tetrahedronInterior v : Set Point) ∩ offFaces v (faces i) =
    place i ⁻¹' (group i).chamber ∩ offFaces v (faces i)
  /-- The ball reached during a passage stays off the other faces. -/
  room : ∀ i : Fin (size + 2), Metric.closedBall (y (τ i.castSucc))
    (τ i.succ - τ i.castSucc + margin) ⊆ offFaces v (faces i)
  /-- Every place between the passages is inside or on an open face. -/
  good : ∀ i : Fin (size + 2),
    Metric.closedBall (y (τ i.castSucc)) margin ⊆ (tetrahedronInterior v : Set Point) ∨
    ∃ k : Face, bary v k (y (τ i.castSucc)) = 0 ∧
      Metric.closedBall (y (τ i.castSucc)) margin ⊆ offFaces v {k}
  /-- No element of the group of the first passage continues the ray straight. -/
  window : ∀ g : (group 0).Element,
    dist (y (τ 0)) (imageMotion (group 0) (place 0) g (y (τ 1))) ≤ τ 1 - τ 0 - margin
  /-- A ray that agrees with the ray at all these times is the ray. -/
  unique : ∀ y' ∈ rays v L, (∀ i : Fin (size + 2), y' (τ i.castSucc) = y (τ i.castSucc)) → y' = y

/-- The times of a cell increase. -/
theorem DecayCell.strictMono {y : Path} (C : DecayCell v L y) : StrictMono C.τ :=
  Fin.strictMono_iff_lt_succ.mpr fun i => by linarith [C.gap i, C.margin_pos]

/-- The places of a cell lie in the first two periods. -/
theorem DecayCell.mem_Icc {y : Path} (C : DecayCell v L y) (i : Fin (C.size + 2)) :
    C.τ i.castSucc ∈ Icc (C.τ 0) (C.τ 0 + L) :=
  ⟨C.strictMono.monotone (Fin.zero_le _),
    C.period ▸ C.strictMono.monotone (Fin.le_last _)⟩

/-- The places after the first one are at least the margin away from it modulo the period. -/
theorem DecayCell.sub_start {y : Path} (C : DecayCell v L y) {i : Fin (C.size + 2)} (hi : i ≠ 0) :
    C.margin ≤ C.τ i.castSucc - C.τ 0 ∧ C.τ i.castSucc - C.τ 0 ≤ L - C.margin := by
  have h1 : (1 : Fin (C.size + 3)) ≤ i.castSucc := by
    have h2 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [Fin.le_def, Fin.val_one, Fin.val_castSucc]
    omega
  have h3 := C.gap 0
  have h4 := C.gap (Fin.last (C.size + 1))
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h3
  rw [Fin.succ_last, C.period] at h4
  have h5 := C.strictMono.monotone h1
  have h6 : C.τ i.castSucc ≤ C.τ (Fin.last (C.size + 1)).castSucc := by
    refine C.strictMono.monotone ?_
    rw [Fin.castSucc_le_castSucc_iff]
    exact Fin.le_last _
  constructor <;> linarith

variable {m : ℕ}

/-- Mark times of positive delays are not negative and smaller than the total delay. -/
theorem markTime_bounds {s : Fin (m + 1) → ℝ} (hs : ∀ i, 0 < s i) (j : Fin (m + 1)) :
    0 ≤ markTime s j ∧ markTime s j < ∑ i, s i := by
  refine ⟨Finset.sum_nonneg fun i _ => (hs i).le, ?_⟩
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ j) (by simp) (hs j)
    fun i _ _ => (hs i).le

/-- A delay is the difference of the next mark time, or the total delay, and the mark time. -/
theorem delay_eq_next (s : Fin (m + 1) → ℝ) (l : Fin (m + 1)) :
    s l = (if h : (l : ℕ) + 1 < m + 1 then markTime s ⟨l + 1, h⟩ else ∑ i, s i) -
      markTime s l := by
  have h1 : markTime s l + s l = ∑ i ∈ Finset.Iic l, s i := by
    rw [markTime, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]
  split_ifs with h
  · have h2 : Finset.Iio (⟨l + 1, h⟩ : Fin (m + 1)) = Finset.Iic l := by
      ext i
      rw [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
      change (i : ℕ) < l + 1 ↔ _
      omega
    change s l = (∑ i ∈ Finset.Iio (⟨l + 1, h⟩ : Fin (m + 1)), s i) - markTime s l
    rw [h2]
    linarith
  · have h2 : Finset.Iic l = Finset.univ := by
      refine Finset.eq_univ_of_forall fun i => ?_
      rw [Finset.mem_Iic, Fin.le_def]
      omega
    rw [h2] at h1
    linarith

/-- Sums of parts of two delay vectors differ by at most the sum of the differences. -/
theorem abs_sum_sub_sum_le {s t : Fin (m + 1) → ℝ} {r : ℝ} (h : ∀ i, |s i - t i| ≤ r)
    (S : Finset (Fin (m + 1))) : |∑ i ∈ S, s i - ∑ i ∈ S, t i| ≤ (m + 1) * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_fin] at h1
  exact_mod_cast h1

/-- The data of a finite family of cells with radii and the width of the time averages. -/
structure CellFamily (v : Fin 4 → Point) (L : ℝ) (ι : Type*) where
  /-- The rays of the cells. -/
  ray : ι → Path
  /-- The cells. -/
  cell : ∀ γ, DecayCell v L (ray γ)
  /-- The radii of the cells. -/
  radius : ι → ℝ
  /-- The radii are small compared with the margins. -/
  radius_le : ∀ γ, 128 * radius γ ≤ (cell γ).margin
  /-- The width of the time averages. -/
  width : ℝ
  /-- The width is positive. -/
  width_pos : 0 < width
  /-- The width is small compared with the radii. -/
  width_le : ∀ γ, 16 * width ≤ radius γ
  /-- The width is small compared with the period. -/
  width_period : 16 * width ≤ L

variable {ι : Type*}

/-- The place with number `i` of the cell `γ`. -/
def CellFamily.time (F : CellFamily v L ι) (γ : ι) (i : Fin ((F.cell γ).size + 2)) : ℝ :=
  (F.cell γ).τ i.castSucc

/-- The position of the ray of the cell `γ` at the place with number `i`. -/
def CellFamily.center (F : CellFamily v L ι) (γ : ι) (i : Fin ((F.cell γ).size + 2)) : Point :=
  F.ray γ (F.time γ i)

/-- The weight that keeps the marks near the places close to the positions of the rays. -/
def CellFamily.near (F : CellFamily v L ι) (S : Finset ι) (s₀ : Fin (m + 1) → ℝ)
    (z : MarkedPoint m) : ℝ :=
  ∏ j, ∏ γ ∈ S, ∏ i, ∏ k ∈ Finset.range 8,
    if |markTime s₀ j + k * ∑ l, s₀ l - F.time γ i| < 2 * F.width then
      plateau (8 * F.radius γ) (‖z.1 j - F.center γ i‖ ^ 2)
    else 1

/-- The weight near the places is smooth. -/
theorem CellFamily.contDiff_near (F : CellFamily v L ι) (S : Finset ι) (s₀ : Fin (m + 1) → ℝ) :
    ContDiff ℝ ∞ (F.near S s₀) := by
  refine contDiff_prod fun j _ => contDiff_prod fun γ _ => contDiff_prod fun i _ =>
    contDiff_prod fun k _ => ?_
  split_ifs
  · exact (contDiff_plateau _).comp
      ((((contDiff_apply ℝ Point j).comp contDiff_fst).sub contDiff_const).norm_sq ℝ)
  · exact contDiff_const

end HearingTetrahedra.Wave.ImageEvaluation
