module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Frame.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Retaining the moved vector in one fixed local reading -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion)
open Lower.Contact (openSquare openSquare_open)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

omit [CompleteSpace H] in
private theorem moved_approx (u : Motion H) (x y : H) :
    ‖u x-x‖ ≤ ‖u y-y‖ + 2*‖x-y‖ := by
  have he : u x-x = (u (x-y)+(u y-y))+(y-x) := by rw [map_sub]; abel
  rw [he]
  calc
    _ ≤ ‖u (x-y)+(u y-y)‖ + ‖y-x‖ := norm_add_le _ _
    _ ≤ (‖u (x-y)‖ + ‖u y-y‖) + ‖y-x‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [u.norm_map, norm_sub_rev y x]; ring

/-- Cyclicity permits one fixed local reading to witness movement of the
given vector in every sufficiently large frame. -/
theorem trial_reading (h : Ambient Ω M) (f : Frames Ω M j D) (x : H) (hx : x ∉ Set.range j) :
    ∃ (A : H →L[ℂ] H) (δ : ℝ), A ∈ M (openSquare 0 1) ∧ 0 < δ ∧ 4*‖x-A Ω‖^2 < δ ∧
      ∀ r : ℝ, 0 < r → ∃ u : Motion H, u.toLinearIsometry.toContinuousLinearMap ∈ D ∧
        u Ω = Ω ∧ Inside M D r u ∧ Inside M D r u⁻¹ ∧ 2*δ ≤ ‖u (A Ω)-A Ω‖^2 := by
  obtain ⟨d,hd,hm⟩ := f x hx
  let C := openSquare 0 1
  have hcyc := h.cyclic C (openSquare_open 0 1) (square_nonempty 0 one_pos)
  obtain ⟨v,⟨A,rfl⟩,hclose⟩ := Metric.mem_closure_iff.mp (hcyc x) (d/16)
    (by positivity)
  have hA : ‖x-A.val Ω‖ < d/16 := by rwa [dist_eq_norm] at hclose
  let δ := (d/4)^2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨A.val,δ,A.property,hδ,?_,?_⟩
  · change 4*‖x-A.val Ω‖^2 < (d/4)^2
    have hh := (sq_lt_sq₀ (mul_nonneg (by norm_num) (norm_nonneg (x-A.val Ω)))
      (div_nonneg hd.le (by norm_num))).mpr
      (show 2*‖x-A.val Ω‖ < d/4 by linarith only [hA,hd])
    nlinarith only [hh]
  · intro r hr
    obtain ⟨u,hu,huΩ,huMove,huIn,huOut⟩ := hm r hr
    refine ⟨u,hu,huΩ,huIn,huOut,?_⟩
    have hmove := huMove.trans (moved_approx u x (A.val Ω))
    have hh : d/2 ≤ ‖u (A.val Ω)-A.val Ω‖ := by linarith only [hA,hmove,hd]
    have hs := (sq_le_sq₀ (div_nonneg hd.le (by norm_num)) (norm_nonneg _)).mpr hh
    change 2*(d/4)^2 ≤ _
    nlinarith only [hs,sq_nonneg d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
