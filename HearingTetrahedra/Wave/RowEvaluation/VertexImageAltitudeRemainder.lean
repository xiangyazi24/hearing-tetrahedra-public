import HearingTetrahedra.Wave.PeriodicTrace.WordBoundPeriod
import HearingTetrahedra.Wave.OrbitCover.CarrierComplement
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndReading
import HearingTetrahedra.Wave.RowEvaluation.BandSectionAssembly

/-!
# The remainder of an altitude band

The rays of an altitude band retrace themselves, so the band is a directed band with one family.
Beside one tight section at each end the rest of the carrier is a remainder.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The remainder of a band does not depend on the labels of the sections. -/
private theorem BandRemainder.reindex {B : DirichletEigenbasis (tetrahedronInterior v)}
    {K : Set Path} {η ε width : ℝ} {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [DecidableEq κ] {X : ι → RaySection v L} {direction : ι → κ} {mass : ι → ℝ}
    (h : BandRemainder v L B K η ε X direction mass width) (e : ι' ≃ ι) :
    BandRemainder v L B K η ε (fun α => X (e α)) (fun α => direction (e α))
      (fun α => mass (e α)) width := by
  classical
  obtain ⟨G, E, p, hG, h⟩ := h
  refine ⟨G, E, p, hG, fun m θ ρ hθ hρ A hA w hw => ?_⟩
  obtain ⟨n, N, M, u, Θ, ρ', hlaw, hweights, hdecay⟩ :=
    h m θ ρ hθ hρ A hA (fun α => w (e.symm α)) fun α j => by
      have h1 := hw (e.symm α) j
      simp only [e.apply_symm_apply] at h1
      exact h1
  have hmass (d : κ) :
      ∑ α ∈ Finset.univ.filter (fun α => direction (e α) = d), mass (e α) =
        ∑ α ∈ Finset.univ.filter (fun α => direction α = d), mass α := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact e.sum_comp fun α => if direction α = d then mass α else 0
  have hsum (z : MarkedPoint (m + 1)) :
      ∑ α, ∑ j, w (e.symm α) j (rotate j z) = ∑ α, ∑ j, w α j (rotate j z) :=
    e.symm.sum_comp fun α => ∑ j, w α j (rotate j z)
  refine ⟨n, N, M, u, Θ, ρ', hlaw, fun d => ?_, ?_⟩
  · rw [hmass d]
    exact hweights d
  · simpa only [hsum] using hdecay

/-- **The remainder of an altitude band** beside one tight section at each end. -/
theorem altitudeEndRemainder_of_isolation (isolation : PeriodIsolation) :
    AltitudeEndRemainder := by
  intro v hv hs B L hL hfirst n rows census proper K hK carried x width endRow data
  refine ⟨1, one_pos, fun nv tA ξ₀ h hwin hh => ?_⟩
  -- the two ends are the two ends of the one directed family
  set e : Fin 2 ≃ Fin 1 × Bool := finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm with he
  have hend (α : Fin 2) : (e α).2 = altitudeEnd α := by
    fin_cases α <;> rfl
  have hend' (β : Fin 1 × Bool) : altitudeEnd (e.symm β) = β.2 := by
    rw [← hend, e.apply_symm_apply]
  have hwindow (β : Fin 1 × Bool) := (hwin (e.symm β)).window (h (e.symm β))
    ⟨(hh _).1, (hh _).2.1⟩
  have hin (β : Fin 1 × Bool) :
      x (bandEnd width β.2) (tA (e.symm β) - h (e.symm β)) ∈ tetrahedronInterior v := by
    obtain ⟨τ, δ, hτ, hδ, win⟩ := hwindow β
    rw [hend'] at win
    have hw : bandEnd width β.2 ∈ Icc 0 width := by
      have h0 := data.band.width_pos.le
      cases β.2
      exacts [⟨le_rfl, h0⟩, ⟨h0, le_rfl⟩]
    refine (win _ hw (le_of_eq_of_le ?_ hδ.le) _ ⟨le_rfl, by linarith⟩).2
    change |bandEnd width β.2 - bandEnd width β.2| = 0
    rw [sub_self, abs_zero]
  have htrans (β : Fin 1 × Bool) : ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
      ∀ s ∈ Icc 0 width, |s - bandEnd width β.2| ≤ δ →
        ∀ t ∈ Icc (tA (e.symm β) - h (e.symm β)) (tA (e.symm β) - h (e.symm β) + τ),
          x s t = x (bandEnd width β.2) t + |s - bandEnd width β.2| • nv (e.symm β) := by
    obtain ⟨τ, δ, hτ, hδ, win⟩ := hwindow β
    rw [hend'] at win
    exact ⟨τ, δ, hτ, hδ, fun s hs hsd t ht => (win s hs hsd t ht).1⟩
  have hunion (y : Path) (hy : y ∈ K) : ∃ i : Fin 1, ∃ s ∈ Icc 0 width, ∃ φ : ℝ,
      y = timeShift ((fun _ : Fin 1 => x) i s) φ := by
    rw [data.union] at hy
    obtain ⟨s, hs', φ, rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨0, s, hs', φ, rfl⟩
  have hmem (_ : Fin 1) (s : ℝ) (hs' : s ∈ Icc 0 width) (φ : ℝ) : timeShift (x s) φ ∈ K := by
    rw [data.union]
    exact mem_iUnion₂.mpr ⟨s, hs', φ, rfl⟩
  obtain ⟨R, hR, hrem⟩ := data.directed.bandRemainder hv hL
    (fun _ s hs' t => ⟨(data.regular s hs' t).2.2.1, (data.regular s hs' t).2.1⟩) hunion hmem
    (isCompact_rays_diff_carrier hv hs hL hfirst.ge hK) (isolation v hv hs L hL hfirst.ge) B
    (fun β => tA (e.symm β) - h (e.symm β)) (fun β => nv (e.symm β)) hin htrans
  refine ⟨R, hR, fun r₀ hr₀ => ?_⟩
  obtain ⟨size, hsize, hrem⟩ := hrem r₀ hr₀
  refine ⟨r₀, size, hr₀.1, hsize, fun X P inner outer η₀ hη₀ hX => ?_⟩
  obtain ⟨η, ε, hη, hε, hR'⟩ := hrem (fun β => X (e.symm β)) (fun β => P (e.symm β))
    (fun β => inner (e.symm β)) (fun β => outer (e.symm β)) (fun β => η₀ (e.symm β))
    (fun _ => r₀) (fun _ => r₀) (fun β => hη₀ _) (fun _ => ⟨le_rfl, le_rfl⟩) fun β => by
      have h1 := hX (e.symm β)
      rw [hend'] at h1
      exact h1
  refine ⟨η, ε, hη, hε, ?_⟩
  have h1 := hR'.reindex e
  simp only [e.symm_apply_apply] at h1
  have h2 : (fun α => (e α).1) = fun _ : Fin 2 => (0 : Fin 1) :=
    funext fun _ => Subsingleton.elim _ _
  rwa [h2] at h1

/-- **The remainder of an altitude band**, with no further hypothesis. -/
theorem altitudeEndRemainder : AltitudeEndRemainder :=
  altitudeEndRemainder_of_isolation periodIsolation

end HearingTetrahedra.Wave.RowEvaluation
