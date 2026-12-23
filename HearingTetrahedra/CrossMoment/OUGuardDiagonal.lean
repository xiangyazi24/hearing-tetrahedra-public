import HearingTetrahedra.CrossMoment.OUExitPayoff
import Mathlib.Data.Nat.Find

noncomputable section
open Filter
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUGuardDiagonal
open OUExitLimit

/-- Exhaust the guards slowly enough that their individual telescope errors
still vanish on the same meshes used for the exit payoff. -/
theorem slow_guard_diagonal (err : ℕ → ℕ → ℝ)
    (h : ∀ k, Tendsto (err k) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n => err (k n) n) atTop (𝓝 0) := by
  classical
  have hwpos (k : ℕ) : 0 < width k := by unfold width; positivity
  have hc (k : ℕ) : ∃ N, ∀ n ≥ N, |err k n| < width k := by
    apply eventually_atTop.1
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (h k) (width k) (hwpos k)
  choose cut HC using hc
  let k := fun n => Nat.findGreatest (fun j => cut j ≤ n) n
  have hm : Monotone k := fun _ _ hmn => Nat.findGreatest_mono (fun _ hj => hj.trans hmn) hmn
  have ht : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro b
    apply eventually_atTop.2
    refine ⟨max b (cut b),fun n hn => ?_⟩
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have htt : ∀ᶠ n : ℕ in atTop, cut (k n) ≤ n := by
    apply eventually_atTop.2
    exact ⟨cut 0,fun n hn => Nat.findGreatest_spec (P:=fun j => cut j ≤ n) (Nat.zero_le n) hn⟩
  refine ⟨k,hm,ht,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := width_lt_eventually hε
  filter_upwards [htt,(tendsto_atTop.1 ht) N] with n hn hk
  simpa [Real.dist_eq] using (HC (k n) n hn).trans (hN (k n) hk)

end HearingTetrahedra.CrossMoment.OUGuardDiagonal
