import HearingTetrahedra.Wave.PeriodicTrace.TraceStatements
import HearingTetrahedra.Wave.ForbiddenArc.TripleRapid
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The marked trace as the limit of a fixed spectral cut

A spectral projection next to one free gap keeps the modes of that gap below a finite rank. The
marked trace is the limit of these truncations. A bound for the limit in terms of finitely many
derivatives of the joint amplitude, on compact sets of positive delays that no periodic ray
visits, therefore gives the rapid decay of the marked trace.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.ForbiddenArc

namespace HearingTetrahedra.Wave.PeriodicTrace

variable {m : ℕ}

/-- The marked trace with the modes of the gap `c` restricted to the first `J`. -/
def cutTrace (f : ℕ → Point → ℂ) (freq : ℕ → ℝ) (w : MarkedPoint m → ℂ) (k : ℝ)
    (c : Fin (m + 1)) (J : ℕ) : ℂ :=
  ∑' n : Fin (m + 1) → ℕ, if n c < J then cyclicMode f freq w k n else 0

/-- Removing the spectral cut gives the marked trace, at every position of the cut. -/
theorem tendsto_cutTrace {f : ℕ → Point → ℂ} (hf : OrthonormalModes f) {freq : ℕ → ℝ}
    (hg : CubicGrowth freq) {w : MarkedPoint m → ℂ} (h : JointTest w) (k : ℝ)
    (c : Fin (m + 1)) :
    Tendsto (cutTrace f freq w k c) atTop (𝓝 (cyclicTrace f freq w k)) := by
  apply tendsto_tsum_of_dominated_convergence (summable_cyclicMode hf hg h k).norm
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (n c)] with J hJ
    rw [if_pos hJ]
  · refine .of_forall fun J n => ?_
    split_ifs
    · exact le_rfl
    · simp

/-- Retained delays and positions, delays first. -/
abbrev DelayPosition (m : ℕ) := (Fin (m + 1) → ℝ) × (Fin (m + 1) → Point)

/-- No normalized compressed ray with the total delay as period passes through the
positions of a tuple in `K` at its retained times. -/
def AwayFromPeriodicRays (v : Fin 4 → Point) (K : Set (DelayPosition m)) : Prop :=
  ¬ ∃ z ∈ K, ∃ Γ : ℝ → CompressedRays.Phase v, CompressedRays.Normalized v Γ ∧ CompressedRays.Covariant Γ (∑ i, z.1 i) ∧
    ∀ i, CompressedRays.space (Γ (∑ j ∈ Finset.univ.filter (fun j => j < i), z.1 j)) = z.2 i

/-- The periodic forbidden trace estimate, without differential marks and without
frequency derivatives: the limit of the trace at a fixed spectral cut is bounded by
every inverse power times finitely many derivatives of the joint amplitude. -/
def PeriodicTraceEstimate (cut : ∀ m : ℕ, Fin (m + 1)) : Prop :=
  ∀ v : Fin 4 → Point, AffineIndependent ℝ v →
    ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (m : ℕ) (K : Set (DelayPosition m)),
      IsCompact K → (∀ z ∈ K, ∀ i, 0 < z.1 i) → AwayFromPeriodicRays v K →
      ∀ N : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ (a : CellAmplitude K ℂ) (A k : ℝ), 0 ≤ A → 1 ≤ k → a.BoundedBy p A →
          ∀ T : ℂ, Tendsto (cutTrace (eigenModes B) (eigenFrequency B)
            (fun z => a.val (z.2, z.1)) k (cut m)) atTop (𝓝 T) → ‖T‖ * k ^ N ≤ C * A

private theorem continuous_space {v : Fin 4 → Point} {Γ : ℝ → CompressedRays.Phase v}
    (h : CompressedRays.Normalized v Γ) : Continuous fun u => CompressedRays.space (Γ u) := by
  have h1 : Continuous fun s => Γ (-2 * s) := continuousOn_univ.mp h.2.2.1
  have h2 : Continuous (CompressedRays.space (v := v)) :=
    Continuous.quotient_lift (by fun_prop) _
  have h3 : (fun u => CompressedRays.space (Γ u)) = fun u => CompressedRays.space (Γ (-2 * (-u / 2))) := by
    funext u
    congr 2
    ring
  rw [h3]
  exact h2.comp (h1.comp (by fun_prop))

/-- A smooth amplitude on a compact set has a common bound for its first derivatives. -/
private theorem exists_boundedBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (a : CellAmplitude K ℂ) (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ a.BoundedBy p A := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j a.val x‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      (a.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using hb
  refine ⟨∑ j ∈ Finset.range (p + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j hj x hx => ?_⟩
  exact ((hC j x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- The estimate at a fixed spectral cut implies the forbidden trace statement. -/
theorem forbiddenTrace_of_estimate {cut : ∀ m : ℕ, Fin (m + 1)}
    (h : PeriodicTraceEstimate cut) : ForbiddenTrace := by
  intro v hv B m w hw hc hpos hray N
  let e : DelayPosition m ≃L[ℝ] MarkedPoint m := ContinuousLinearEquiv.prodComm ℝ _ _
  let K : Set (DelayPosition m) := e ⁻¹' tsupport w
  have hK : IsCompact K := e.toHomeomorph.isCompact_preimage.mpr hc.isCompact
  have hcomplex : JointTest (fun z => ((w z : ℝ) : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hw, hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
  let a : CellAmplitude K ℂ :=
    { val := fun z => ((w (e z) : ℝ) : ℂ)
      smooth := hcomplex.1.comp e.contDiff
      supported := by
        apply closure_minimal _ ((isClosed_tsupport w).preimage e.continuous)
        intro z hz
        apply subset_tsupport w
        intro h0
        exact hz (by simp [h0]) }
  have haway : AwayFromPeriodicRays v K := by
    rintro ⟨z, hz, Γ, hn, hcov, hs⟩
    refine hray (e z) hz ⟨fun u => CompressedRays.space (Γ u), continuous_space hn⟩
      ⟨Γ, hn, hcov, fun _ => rfl⟩ fun i => ?_
    have hset : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by
      ext j
      simp
    have hi := hs i
    rw [hset] at hi
    exact hi.symm
  obtain ⟨p, C, _, hb⟩ := h v hv B m K hK (fun z hz i => hpos (e z) hz i) haway N
  obtain ⟨A, hA, hab⟩ := exists_boundedBy hK a p
  refine ⟨C * A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [le_div_iff₀ (by positivity)]
  exact hb a A k hA hk hab _ (tendsto_cutTrace (orthonormal_eigenModes B)
    (cubicGrowth_eigenFrequency B) hcomplex k (cut m))

end HearingTetrahedra.Wave.PeriodicTrace
