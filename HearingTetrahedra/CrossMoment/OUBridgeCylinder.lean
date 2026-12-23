import HearingTetrahedra.CrossMoment.OUGridMarks
import HearingTetrahedra.CrossMoment.BridgeGuardProduct

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace HearingTetrahedra.CrossMoment.OUBridgeCylinder
open OUGaussianKernel OUGridFlatten OUWarpedGrid OUGridMarks OUKilledDyadic
open BridgeInnovations BridgeChainDensity

def phys (τ : ℝ) (n : ℕ) : Fin ((marks n 0 τ).length+1) → ℝ :=
  Fin.cons 0 (marks n 0 τ).get

def tick (τ : ℝ) (n : ℕ) (i : Fin ((marks n 0 τ).length+1)) : ℝ≥0 :=
  (elapsed τ (phys τ n i)).toNNReal

def finish (τ : ℝ) : ℝ≥0 := (Real.sinh τ).toNNReal

theorem phys_range {τ : ℝ} (hτ : 0<τ) (n : ℕ) (i) : phys τ n i∈Ico 0 τ := by
  refine Fin.cases (by simpa [phys] using (show (0:ℝ)∈Ico 0 τ from ⟨le_rfl,hτ⟩))
    (fun j ↦ ?_) i
  have h := OUGridMarks.interior n hτ (List.get_mem (marks n 0 τ) j)
  simpa only [phys,Fin.cons_succ,Set.mem_Ico] using And.intro h.1.le h.2

theorem phys_strict {τ : ℝ} (hτ : 0<τ) (n : ℕ) : StrictMono (phys τ n) := by
  let L := marks n 0 τ
  have h : ((0:ℝ)::L).Pairwise (·<·) := List.pairwise_cons.mpr
    ⟨fun j hj ↦ (OUGridMarks.interior n hτ hj).1,OUGridMarks.ordered n hτ⟩
  have he : ((0:ℝ)::L).get = phys τ n := by
    funext j
    exact Fin.cases (by simp [phys])
      (fun i ↦ by simp [phys,L]) j
  intro i j hij
  rw [← he]
  exact List.pairwise_iff_get.mp h i j hij

theorem tick_val {τ : ℝ} (hτ : 0<τ) (n : ℕ) (i) :
    (tick τ n i:ℝ) = elapsed τ (phys τ n i) := by
  have hr := phys_range hτ n i
  exact Real.coe_toNNReal _ (elapsed_maps hτ ⟨hr.1,hr.2.le⟩).1

theorem finish_val {τ : ℝ} (hτ : 0<τ) : (finish τ:ℝ) = Real.sinh τ := by
  apply Real.coe_toNNReal
  simpa only [(elapsed_ends hτ).2] using
    (elapsed_maps hτ (show τ ∈ Icc 0 τ from ⟨hτ.le,le_rfl⟩)).1

theorem tick_zero {τ : ℝ} (hτ : 0<τ) (n : ℕ) : tick τ n 0 = 0 := by
  apply NNReal.eq
  simp only [tick_val hτ,phys,Fin.cons_zero,(elapsed_ends hτ).1,NNReal.coe_zero]

theorem tick_strict {τ : ℝ} (hτ : 0<τ) (n : ℕ) : StrictMono (tick τ n) := by
  intro i j hij
  have hi := phys_range hτ n i
  have hj := phys_range hτ n j
  change (tick τ n i:ℝ) < (tick τ n j:ℝ)
  rw [tick_val hτ,tick_val hτ]
  exact elapsed_strictMonoOn hτ ⟨hi.1,hi.2.le⟩ ⟨hj.1,hj.2.le⟩ (phys_strict hτ n hij)

theorem tick_before {τ : ℝ} (hτ : 0<τ) (n : ℕ) (i) : tick τ n i < finish τ := by
  have hi := phys_range hτ n i
  change (tick τ n i:ℝ) < (finish τ:ℝ)
  rw [tick_val hτ,finish_val hτ,← (elapsed_ends hτ).2]
  exact elapsed_strictMonoOn hτ ⟨hi.1,hi.2.le⟩ ⟨hτ.le,le_rfl⟩ hi.2

theorem pathMass_segments {τ : ℝ} (hτ : 0<τ) (n : ℕ) (x : Plane)
    (Y : Fin (marks n 0 τ).length → Plane) :
    pathMass (elapsed τ) (marks n 0 τ) 0 τ x x Y =
      ENNReal.ofReal (∏ i, BridgeGuardProduct.segments x (finish τ) (tick τ n) Y i) := by
  let L := marks n 0 τ
  let t := tick τ n
  let K (i : Fin L.length) := heat ((t i.succ:ℝ)-t i.castSucc) (Fin.cons (α := fun _ => Plane) x Y i.castSucc) (Y i)
  let R := heat ((finish τ:ℝ)-t (Fin.last L.length)) (Fin.cons (α := fun _ => Plane) x Y (Fin.last L.length)) x
  have hk (i : Fin L.length) : 0 ≤ K i := (heat_pos (sub_pos.mpr
    (show (t i.castSucc:ℝ)<t i.succ from tick_strict hτ n (Fin.castSucc_lt_succ : i.castSucc < i.succ))) _ _).le
  rw [BridgeGuardProduct.segments,Fin.prod_snoc]
  change pathMass (elapsed τ) L 0 τ x x Y = ENNReal.ofReal ((∏ i,K i)*R)
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hk i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hk i),pathMass_product]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl
    intro i _
    simp only [K,t,tick_val hτ,phys,step,Fin.cons_succ,L]
  · simp only [R,t,tick_val hτ,finish_val hτ,← (elapsed_ends hτ).2,phys,step,L]

end HearingTetrahedra.CrossMoment.OUBridgeCylinder
