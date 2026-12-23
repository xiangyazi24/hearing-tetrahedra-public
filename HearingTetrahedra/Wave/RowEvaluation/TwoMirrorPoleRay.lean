import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorPoleChain

/-!
# The end of a band from a two-mirror orbit with an optical centre

The difference of the two azimuths of a two-mirror orbit is optical when the centre is optical,
so the unfolding data of the orbit form the end of a band at the wedge of the active edge with
the sign `1`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- **The unfolded ray of an optical two-mirror orbit is the end of a band.** -/
theorem exists_mirror_wedgeEnd {L : ℝ} {key : Key} (hden : key.den key.c₀ = 0)
    {δ a b c d η x : ℝ} (hc : MirrorConstants a b c d) (hη : η = 1 ∨ η = -1) (hx : 0 < x)
    (hψ : δ + Real.arctan (η * key.c₀) ∈ Ioo 0 key.angle)
    (hφ : δ - Real.arctan (η * key.c₀) ∈ Ioo 0 key.angle)
    {e G : Point ≃ᵃⁱ[ℝ] Point} {o : OrthonormalBasis (Fin 3) ℝ Point} {p₀ A side : Point}
    (frame : MirrorFrame e (δ + Real.arctan (η * key.c₀)) (δ - Real.arctan (η * key.c₀))
      a b c d x (L - x) o p₀ G)
    (hfoot : e A = 0) (hside : G.linearIsometryEquiv (o 0) = side)
    {r : ℕ} {model : Fin (r + 1) → WaveModel} {place : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point}
    {image : (j : Fin (r + 1)) → (model j).images.Element} {delay : Fin (r + 1) → ℝ}
    {center : Fin (r + 2) → Point}
    (unfolds : UnfoldsTo (fun t => A + t • side) (r + 1) model place image delay center
      (AffineIsometryEquiv.refl ℝ Point) x)
    (returns : center (Fin.last (r + 1)) = p₀)
    (motion : ∀ z, pathMotion (r + 1) model place image z = G z)
    (pos : ∀ m, 0 < delay m) (total : x + x + ∑ m, delay m = L) :
    ({ opening := key.angle, edge := e, outAzimuth := δ + Real.arctan (η * key.c₀),
       inAzimuth := δ - Real.arctan (η * key.c₀), sign := 1, slope := a, start := x, reach := x,
       model := model, place := place, image := image, delay := delay, center := center,
       base := p₀, frame := o, turn := G } : WedgeEnd r).Fits L := by
  obtain ⟨ψ, hψe⟩ : ∃ z, z = δ + Real.arctan (η * key.c₀) := ⟨_, rfl⟩
  obtain ⟨φ, hφe⟩ : ∃ z, z = δ - Real.arctan (η * key.c₀) := ⟨_, rfl⟩
  rw [← hψe] at hψ frame ⊢
  rw [← hφe] at hφ frame ⊢
  have hd := hc.d_pos
  have had : a ^ 2 + d ^ 2 = 1 := hc.unit
  have hroot : Real.sqrt (1 - a ^ 2) = d := by
    rw [show 1 - a ^ 2 = d ^ 2 by linear_combination -had, Real.sqrt_sq hd.le]
  let D : WedgeEnd r :=
    { opening := key.angle
      edge := e
      outAzimuth := ψ
      inAzimuth := φ
      sign := 1
      slope := a
      start := x
      reach := x
      model := model
      place := place
      image := image
      delay := delay
      center := center
      base := p₀
      frame := o
      turn := G }
  have hexit : D.exitRay = fun t => A + t • side := by
    funext t
    have h1 : e.linearIsometryEquiv side = D.exitVector := by
      have h2 : HasParts ψ (e.linearIsometryEquiv side) d 0 a := hside ▸ frame.firstImage
      refine h2.ext ?_
      have h3 := Real.sin_sq_add_cos_sq ψ
      refine ⟨?_, ?_, ?_⟩
      · simp only [radialPart, WedgeEnd.exitVector, D, hroot, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination d * h3
      · simp only [angularPart, WedgeEnd.exitVector, D, hroot, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · simp [WedgeEnd.exitVector, D]
    change e.symm (t • D.exitVector) = A + t • side
    refine e.injective ?_
    rw [AffineIsometryEquiv.apply_symm_apply, ← h1, ← map_smul]
    have h4 : e (A + t • side) = e A + e.linearIsometryEquiv (t • side) := by
      simpa [add_comm] using e.map_vadd A (t • side)
    rw [h4, hfoot, zero_add]
  change D.Fits L
  exact
    { opening_mem := ⟨key.anglePos, key.angleLt⟩
      opening_sin := by
        change Real.sin (Real.pi * (Real.pi / key.angle)) ≠ 0
        intro hs
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
        rw [mul_comm Real.pi] at hn
        exact key.active n (mul_right_cancel₀ Real.pi_ne_zero hn).symm
      out_mem := hψ
      in_mem := hφ
      sign_eq := Or.inl rfl
      optical := by
        change Real.cos (Real.pi / key.angle * (ψ - 1 * φ)) =
          Real.cos (Real.pi * (Real.pi / key.angle))
        have h1 := sub_eq_zero.mp hden
        have h2 : Real.pi / key.angle * (ψ - 1 * φ) =
            η * (2 * key.nu * Real.arctan key.c₀) := by
          rw [hψe, hφe, Key.nu]
          rcases hη with rfl | rfl
          · rw [one_mul]; ring
          · rw [neg_one_mul, Real.arctan_neg]; ring
        rw [h2, show Real.pi / key.angle = key.nu from rfl, ← h1]
        rcases hη with rfl | rfl
        · rw [one_mul]
        · rw [neg_one_mul, Real.cos_neg]
      slope_lt := by
        change a ^ 2 < 1
        nlinarith
      start_pos := hx
      reach_pos := hx
      base_parts := by
        change HasParts φ (e p₀) (x * Real.sqrt (1 - a ^ 2)) 0 (-(x * a))
        rw [hroot]
        exact frame.base
      unfolds := by
        change UnfoldsTo D.exitRay _ _ _ _ _ _ _ x
        rw [hexit]
        exact unfolds
      returns := returns
      turn_eq := motion
      delay_pos := pos
      total := total }

end HearingTetrahedra.Wave.RowEvaluation
