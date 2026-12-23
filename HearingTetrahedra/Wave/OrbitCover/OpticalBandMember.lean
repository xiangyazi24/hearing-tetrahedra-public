import HearingTetrahedra.Wave.OrbitCover.OpticalBandFill
import HearingTetrahedra.Wave.OrbitCover.OpticalBandAxis
import HearingTetrahedra.Wave.OrbitCover.OpticalEndsDistinctMembers
import HearingTetrahedra.Wave.OrbitCover.AltitudeCoverStatements
import HearingTetrahedra.Wave.ImageEvaluation.ImageFamily

/-! # The local chart at a member of an optical component which carries no row -/

open Set Filter
open scoped Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.CompressedRays HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Tet} {L : ℝ}

private theorem continuous_timeShift_left (s : ℝ) : Continuous fun z : Path => timeShift z s :=
  ContinuousMap.continuous_precomp
    (⟨fun u => u + s, continuous_id.add_const s⟩ : C(ℝ, ℝ))

private theorem timeShift_add_neg (z : Path) (s : ℝ) : timeShift (timeShift z s) (-s) = z := by
  ext1 u
  change z (u + -s + s) = z u
  rw [neg_add_cancel_right]

private theorem timeShift_neg_add (z : Path) (s : ℝ) : timeShift (timeShift z (-s)) s = z := by
  ext1 u
  change z (u + s + -s) = z u
  rw [add_neg_cancel_right]

/-- A chart at a time shift of `y` is a chart at `y`. -/
theorem BandChart.of_timeShift {J : Set ℝ} {y : Path} {s : ℝ} {c : ℝ → Path}
    (h : BandChart (rays v L) J (timeShift y s) c) :
    BandChart (rays v L) J y (fun b => timeShift (c b) (-s)) where
  cont := (continuous_timeShift_left (-s)).comp_continuousOn h.cont
  zero := by rw [h.zero, timeShift_add_neg]
  mem b hb := periodicRay_shiftPath (h.mem b hb) (-s)
  inj a ha b hb hab := by
    refine h.inj a ha b hb ?_
    rw [range_timeShift_eq_of_shift] at hab
    obtain ⟨θ, hθ⟩ := hab
    refine ⟨s + θ, ?_⟩
    have h1 := congrArg (fun z => timeShift z s) hθ
    simp only [timeShift_neg_add] at h1
    rw [← h1]
    ext1 u
    change c a (u + (s + θ)) = c a (u + s + θ)
    rw [add_assoc]
  fill U hU b hb := by
    have h1 := h.fill U hU b hb
    have h2 : Tendsto (fun z : Path => timeShift z s) (𝓝 (timeShift (c b) (-s))) (𝓝 (c b)) := by
      have h3 := (continuous_timeShift_left s).tendsto (timeShift (c b) (-s))
      rwa [timeShift_neg_add] at h3
    filter_upwards [h2.eventually h1] with z hz hzr
    obtain ⟨t, ht, θ, hθ⟩ := hz (periodicRay_shiftPath hzr s)
    refine ⟨t, ht, ?_⟩
    rw [range_timeShift_eq_of_shift]
    refine ⟨-s + θ, ?_⟩
    have h4 := congrArg (fun w => timeShift w (-s)) hθ
    simp only [timeShift_add_neg] at h4
    rw [← h4]
    ext1 u
    change c t (u + (-s + θ)) = c t (u + -s + θ)
    rw [add_assoc]

variable {hv : AffineIndependent ℝ v} {hL : 0 < L} {n : ℕ} {rows : Fin n → PhysicalRow v hv L hL}

/-- **The two sided chart at a member of an optical component which carries no row.** The
hypotheses `hdet` and `hprim` say that the holonomy reverses orientation and that the period is
primitive. -/
theorem localOpticalChart_of_member (hs : WaveShape v) (clock : firstActive v = (L : WithTop ℝ))
    (census : CompleteFirstActiveCensus v hv L hL rows) (proper : ∀ i, ProperOwner (rows i))
    {i : Fin n} (hi : OpticalTwoMirror (rows i).row) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hcar : Carries v L (range (timeShift y₀)) (rows i).contact) {y : Path}
    (hy : y ∈ connectedComponentIn (rays v L) y₀)
    (hno : ∀ j, ¬ Carries v L (range (timeShift y)) (rows j).contact)
    (hdet : ∀ (s : ℝ) (m : ℕ) (τ : ℕ → ℝ) (d : ℕ → Point) (M : ℕ → Point ≃ᵃⁱ[ℝ] Point)
      (c : ℕ → Point), Unfolding v (timeShift y s) L m τ d M c →
      LinearMap.det ((holonomy M m).linearIsometryEquiv.toLinearEquiv :
        Point →ₗ[ℝ] Point) = -1)
    (hprim : ∀ θ : ℝ, (∀ u, y (u + θ) = y u) → ∃ k : ℤ, θ = k * L) :
    LocalOpticalChart rows y := by
  obtain ⟨hlaw, -, -, hcard, hchart, htr⟩ :=
    opticalMember hs clock census proper hi hy₀ hcar hy hno
  have hray : PeriodicRay v L y := connectedComponentIn_subset (rays v L) y₀ hy
  obtain ⟨s, -, hin⟩ := htr 0 1 one_pos
  have hray' : PeriodicRay v L (timeShift y s) := periodicRay_shiftPath hray s
  have hlaw' := hlaw.timeShift s
  have hchart' (t : ℝ) : HasChart v (timeShift y s t) := hchart (t + s)
  have hin' (k : Face) : 0 < bary v k (timeShift y s 0) := by
    change 0 < bary v k (y (0 + s))
    rw [zero_add]
    exact hin k
  obtain ⟨m, τ, d, M, c, hU, -⟩ := exists_unfolding hv hL hray' hlaw' hchart' hin'
  have hd : d m = d 0 := by simpa using hU.dir_period 0
  have hfix : (holonomy M m).linearIsometryEquiv (d 0) = d 0 := by
    conv_lhs => rw [← hd]
    exact hU.holonomy_dir m
  obtain ⟨e, he, hAe, horth, hspan⟩ :=
    exists_fixed_normal_axis _ (hdet s m τ d M c hU) (hU.norm 0) hfix
  have hprim' (θ : ℝ) (h : ∀ u, timeShift y s (u + θ) = timeShift y s u) :
      ∃ k : ℤ, θ = k * L := by
    refine hprim θ fun u => ?_
    have h1 := h (u - s)
    change y (u - s + θ + s) = y (u - s + s) at h1
    rwa [sub_add_cancel, show u - s + θ + s = u + θ by ring] at h1
  obtain ⟨cf, hcf⟩ := exists_bandChart_of_followsImageLaw hv hs hL clock.ge hU hlaw'
    (fun t => hcard (t + s)) he hAe horth hspan hprim'
  exact Or.inl ⟨⟨_, hcf.of_timeShift⟩, hno⟩

end HearingTetrahedra.Wave.OrbitCover
