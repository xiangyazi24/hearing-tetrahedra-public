/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The lines above are the header of the original file,
library/MathlibExt/Analysis/Calculus/DividedDifference.lean in ATLAS,
https://github.com/facebookresearch/atlas-lean.
It is licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
Changes: the iterated Rolle theorem and the mean value theorem assume smoothness on the open unit
interval only, with the nodes in it, and the divided difference has its own definition.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Lagrange

/-!
# Divided-difference mean values on the unit interval

Lagrange interpolation and iterated Rolle reductions give the coefficient
mean-value identity for strictly ordered nodes in the open unit interval.
The local smoothness hypothesis avoids any extension past the endpoints.
-/

/-
The induction splits before applying Rolle to adjacent nodes. At a nonzero
successor, the derivative itself is smooth enough for the induction hypothesis
and strict monotonicity of the intermediate zeros follows from the original
nodes. The final coefficient formula uses only the interpolating polynomial.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie.DividedDifference

open Polynomial

/-- The leading-coefficient form of the divided difference of order `k`. -/
def coefficient {k : ℕ} (f : ℝ → ℝ) (x : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i, f (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)

/-- Iterated Rolle reductions for smooth functions on the open unit interval. -/
private theorem exists_iteratedDeriv_eq_zero_on_unit {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ioo 0 1))
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hxmem : ∀ i, x i ∈ Set.Ioo 0 1)
    (hfx : ∀ i, f (x i) = 0) :
    ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, ⟨le_rfl, hx.monotone (by simp)⟩, by simpa using hfx 0⟩
  | succ n ih =>
    have hf' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Set.Ioo 0 1) := by exact_mod_cast hf
    have hd : ContDiffOn ℝ n (deriv f) (Set.Ioo 0 1) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hf').2.2
    have hrolle : ∀ i : Fin (n + 1),
        ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := fun i =>
      exists_deriv_eq_zero (hx Fin.castSucc_lt_succ)
        (hf.continuousOn.mono fun y hy =>
          ⟨(hxmem i.castSucc).1.trans_le hy.1, hy.2.trans_lt (hxmem i.succ).2⟩)
        (by rw [hfx, hfx])
    choose z hz hz0 using hrolle
    have hzmono : StrictMono z := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      calc z i.castSucc < x i.castSucc.succ := (hz _).2
        _ = x i.succ.castSucc := congrArg x (Fin.ext rfl)
        _ < z i.succ := (hz _).1
    have hzmem : ∀ i, z i ∈ Set.Ioo 0 1 := fun i =>
      ⟨(hxmem i.castSucc).1.trans (hz i).1, (hz i).2.trans (hxmem i.succ).2⟩
    obtain ⟨ξ, hξ, hξ0⟩ := ih hd hzmono hzmem hz0
    have h0 : x (Fin.castSucc (0 : Fin (n + 1))) = x 0 := by simp
    have hl : x (Fin.last n).succ = x (Fin.last (n + 1)) := by simp
    refine ⟨ξ, ⟨?_, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    · rw [← h0]
      exact (hz 0).1.le.trans hξ.1
    · rw [← hl]
      exact hξ.2.trans (hz (Fin.last n)).2.le

/-- Iterating the ordinary derivative evaluates the iterated polynomial
derivative in the same order. -/
private theorem iteratedDeriv_polynomial (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun x => p.eval x) = fun x => (Polynomial.derivative p).eval x from
        funext fun x => p.deriv, ih, Function.iterate_succ_apply]

/-- The `k`-fold derivative of a polynomial of degree at most `k` is its
leading coefficient multiplied by `k!`. -/
private theorem iterate_derivative_of_natDegree_le {p : ℝ[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) :
    Polynomial.derivative^[k] p = C ((k.factorial : ℝ) * p.coeff k) := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.descFactorial_self, nsmul_eq_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp [hm.ne']

/-- The divided-difference mean-value identity on the open unit interval: some
intermediate point has `f⁽ᵏ⁾(ξ) = k!` times the explicit node coefficient. -/
theorem exists_iteratedDeriv_eq_factorial_mul_coefficient
    {k : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Set.Ioo 0 1))
    {x : Fin (k + 1) → ℝ} (hx : StrictMono x) (hxmem : ∀ i, x i ∈ Set.Ioo 0 1) :
    ∃ ξ ∈ Set.Ioo 0 1, iteratedDeriv k f ξ = (k.factorial : ℝ) * coefficient f x := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = Lagrange.interpolate Finset.univ x (fun i => f (x i)) :=
    ⟨_, rfl⟩
  have hinj : Set.InjOn x ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
    hx.injective.injOn
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card - 1 = k := by simp
  have hnode : ∀ i, P.eval (x i) = f (x i) := fun i => by
    rw [hP]
    exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
  have hdeg : P.natDegree ≤ k := by
    have h := Lagrange.degree_interpolate_le (fun i => f (x i)) hinj
    rw [hcard, ← hP] at h
    exact Polynomial.natDegree_le_of_degree_le h
  have hcoeff : P.coeff k = coefficient f x := by
    have h := Lagrange.coeff_eq_sum hinj
      (Lagrange.degree_interpolate_lt (fun i => f (x i)) hinj)
    rw [hcard, ← hP] at h
    rw [h, coefficient]
    simp only [hnode]
  have hpc : ContDiff ℝ k (fun x => P.eval x) := by
    simpa [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) k
  have hzero : ∀ i, (f - fun x => P.eval x) (x i) = 0 := fun i => by
    simp only [Pi.sub_apply, hnode, sub_self]
  obtain ⟨ξ, hξ, h0⟩ := exists_iteratedDeriv_eq_zero_on_unit
    (hf.sub hpc.contDiffOn) hx hxmem hzero
  have hξmem : ξ ∈ Set.Ioo 0 1 :=
    ⟨(hxmem 0).1.trans_le hξ.1, hξ.2.trans_lt (hxmem (Fin.last k)).2⟩
  refine ⟨ξ, hξmem, ?_⟩
  change iteratedDeriv k (f - fun x => P.eval x) ξ = 0 at h0
  rw [iteratedDeriv_sub (hf.contDiffAt (isOpen_Ioo.mem_nhds hξmem)) hpc.contDiffAt,
    iteratedDeriv_polynomial, iterate_derivative_of_natDegree_le hdeg, hcoeff] at h0
  simp only [Polynomial.eval_C] at h0
  linarith

end HearingTetrahedra.StrictTie.DividedDifference
