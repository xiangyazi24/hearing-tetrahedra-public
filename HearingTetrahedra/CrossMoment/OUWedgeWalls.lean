import HearingTetrahedra.CrossMoment.OUWedgeGenerator
import HearingTetrahedra.CrossMoment.OUKilledDyadic

noncomputable section
namespace HearingTetrahedra.CrossMoment.OUWedgeWalls
open OUStopped OUWedgeGenerator

/-- Walls are tested using the two affine inequalities of the killed
kernel. Both walls and the apex are included. -/
theorem physical_wall_zero {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (k j : ℕ) (x : Plane)
    (h0 : 0 ≤ x 0) (h1 : 0 ≤ Real.sin θ*x 1-Real.cos θ*x 0)
    (wall : x 0=0 ∨ Real.sin θ*x 1-Real.cos θ*x 0=0) :
    mode ((k:ℝ)*Real.pi/θ) j x = 0 := by
  apply mode_wall hθ.ne' k j x
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  by_cases hx : x 0=0
  · left
    have h : 0 ≤ Real.sin θ*x 1 := by simpa [hx] using h1
    exact Complex.arg_eq_zero_iff.mpr (by
      rw [coord_re,coord_im]; exact ⟨nonneg_of_mul_nonneg_right h hs,hx⟩)
  · right
    have hw := wall.resolve_left hx
    let r := x 0/Real.sin θ
    have hr : 0 < r := div_pos (lt_of_le_of_ne h0 (Ne.symm hx)) hs
    have re : x 1=r*Real.cos θ := by dsimp only [r]; field_simp [hs.ne']; linarith
    have im : x 0=r*Real.sin θ := by dsimp only [r]; rw [div_mul_cancel₀ _ hs.ne']
    have rep : coord x=(r:ℂ)*((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) := by
      apply Complex.ext
      · simpa [Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re,-Complex.ofReal_cos,-Complex.ofReal_sin] using re
      · simpa [Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re,-Complex.ofReal_cos,-Complex.ofReal_sin] using im
    rw [rep]
    simpa only [←Complex.ofReal_cos,←Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I hr (show θ ∈ Set.Ioc (-Real.pi) Real.pi from
        ⟨by linarith [Real.pi_pos],hπ.le⟩)

end HearingTetrahedra.CrossMoment.OUWedgeWalls
