import HearingTetrahedra.Wave.ImageEvaluation.ImageFamily
import HearingTetrahedra.Wave.ImageEvaluation.OrbitIsolation
import HearingTetrahedra.Wave.OrbitCover.OpticalBandAxis
import HearingTetrahedra.Wave.OrbitCover.StraightArcInterior

/-!
# The straight band of an arc of image rays with a glide

An arc of periodic rays whose interior members follow the image law, visit no vertex and return
with a glide reflection has the local form of a straight band, once straight charts at its two
end members are given.
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Fin 4 → Point} {L : ℝ}

/-- The facts about an interior member of an arc of image rays with a glide: it follows the image
law, visits no vertex and no active edge, meets the interior, has primitive period `L`, and the
composite of the motions of each of its unfoldings reverses orientation. -/
structure GlideMember (v : Fin 4 → Point) (L : ℝ) (y : Path) : Prop where
  /-- The member follows the image law. -/
  law : FollowsImageLaw v y
  /-- No point of the member lies on three faces. -/
  noVertex : ∀ t, (contactFaces v (y t)).card ≤ 2
  /-- There is a chart at every point. -/
  chart : ∀ t, HasChart v (y t)
  /-- The holonomy reverses orientation. -/
  glide : ∀ (s : ℝ) (n : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
    (c : ℕ → Point), Unfolding v (timeShift y s) L n τ d M c →
    LinearMap.det ((holonomy M n).linearIsometryEquiv.toLinearEquiv : Point →ₗ[ℝ] Point) = -1
  /-- The period is primitive. -/
  primitive : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L

/-- **The straight chart at an interior member of an arc of image rays.** -/
theorem exists_straightChart_of_glideMember (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 1)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (rays_mem : ∀ q ∈ Icc (0 : ℝ) 1, x q ∈ rays v L)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      range (timeShift (x a)) = range (timeShift (x b)) → a = b)
    (inside : ∃ t : ℝ, x p t ∈ tetrahedronInterior v) (member : GlideMember v L (x p)) :
    ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x p r θ σ := by
  obtain ⟨s, hin⟩ := inside
  have hray : PeriodicRay v L (timeShift (x p) s) := periodicRay_shiftPath (rays_mem p hp) s
  have law : FollowsImageLaw v (x p) := member.law
  have hlaw : FollowsImageLaw v (timeShift (x p) s) := law.timeShift s
  have hchart (t : ℝ) : HasChart v (timeShift (x p) s t) := member.chart (t + s)
  have hin' (k : Face) : 0 < bary v k (timeShift (x p) s 0) := by
    change 0 < bary v k (x p (0 + s))
    rw [zero_add]
    exact (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mp hin k
  obtain ⟨n, τ, d, M, c, hU, -⟩ := exists_unfolding hv hL hray hlaw hchart hin'
  have hd : d n = d 0 := by simpa using hU.dir_period 0
  have hfix : (holonomy M n).linearIsometryEquiv (d 0) = d 0 := by
    conv_lhs => rw [← hd]
    exact hU.holonomy_dir n
  obtain ⟨e, he, hAe, horth, hspan⟩ :=
    exists_fixed_normal_axis _ (member.glide s n τ d M c hU) (hU.norm 0) hfix
  have noVertex (t : ℝ) : (contactFaces v (timeShift (x p) s t)).card ≤ 2 :=
    member.noVertex (t + s)
  have hopen : ∀ᶠ z : Path in 𝓝 (timeShift (x p) s), z ∈ rays v L → FollowsImageLaw v z :=
    eventually_followsImageLaw_of_no_vertex hv hs hL hle hlaw noVertex
  exact exists_straightChart_of_unfolding hv hx hp hU he hAe horth hspan hopen
    member.primitive (eventually_mem_nhdsWithin.mono rays_mem) hinj

/-- **The straight band of an arc of image rays with a glide.** -/
theorem exists_straightBand_of_glideArc (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    (hL : 0 < L) (hle : (L : WithTop ℝ) ≤ firstActive v) {x : ℝ → Path}
    (hx : ContinuousOn x (Icc 0 1)) (rays_mem : ∀ q ∈ Icc (0 : ℝ) 1, x q ∈ rays v L)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      range (timeShift (x a)) = range (timeShift (x b)) → a = b)
    (inside : ∀ q ∈ Icc (0 : ℝ) 1, ∃ t : ℝ, x q t ∈ tetrahedronInterior v)
    (members : ∀ p ∈ Ioo (0 : ℝ) 1, GlideMember v L (x p))
    (start : ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x 0 r θ σ)
    (finish : ∃ r > 0, ∃ θ σ : ℝ → ℝ, StraightChart v x 1 r θ σ) :
    ∃ (width : ℝ) (z : ℝ → Path) (g θ : ℝ → ℝ), StraightBand v z width ∧
      ContinuousOn z (Icc 0 width) ∧ BijOn g (Icc 0 width) (Icc 0 1) ∧
      (∀ s ∈ Icc 0 width, z s = timeShift (x (g s)) (θ s)) ∧
      ∀ s₀ ∈ Icc 0 width, ∃ E : Set ℝ, E.Countable ∧
        ∀ t₀ : ℝ, z s₀ t₀ ∈ tetrahedronInterior v → t₀ ∉ E →
          ∃ (n d : Point) (τ δ : ℝ), ‖n‖ = 1 ∧ ‖d‖ = 1 ∧ ⟪n, d⟫ = 0 ∧ 0 < τ ∧ 0 < δ ∧
            (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), z s₀ t = z s₀ t₀ + (t - t₀) • d) ∧
            ∀ s ∈ Icc 0 width, |s - s₀| ≤ δ → ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
              z s t = z s₀ t + (s - s₀) • n := by
  refine exists_straightBand_of_charts hx inside fun p hp => ?_
  rcases hp.1.eq_or_lt with h0 | h0
  · exact h0 ▸ start
  rcases hp.2.eq_or_lt with h1 | h1
  · exact h1.symm ▸ finish
  exact exists_straightChart_of_glideMember hv hs hL hle hx hp rays_mem hinj (inside p hp)
    (members p ⟨h0, h1⟩)

end HearingTetrahedra.Wave.OrbitCover
