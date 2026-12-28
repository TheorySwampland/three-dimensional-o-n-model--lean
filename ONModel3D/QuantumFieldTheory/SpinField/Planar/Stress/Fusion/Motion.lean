module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Variation

/-!
# Dilation and rotation identities at a magnetic center

A rotation of the exterior variables pulls the interior position back
by the inverse rotation. The matrix contribution is its commutator
with the infinitesimal generator.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff
open Matrix Motion

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

private theorem moving_word {F : Config 2 n → ℝ} (hf : DifferentiableAt ℝ F x)
    (b c : Fin 3) :
    HasDerivAt (fun r => F (frame 1 (turn b c r) x))
      (fderiv ℝ F x (Insertion.Radial.angular x b c)) 0 := by
  have hd : HasFDerivAt F (fderiv ℝ F x) (frame 1 (turn b c 0) x) := by
    simpa only [turn_zero, frame_one, one_smul] using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 (turn_deriv_frame b c x)

/-- The infinitesimal rotation of the spatial polarization at the
interior stress insertion. -/
theorem rotation_correlator (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (b c : Fin 3) :
    fderiv ℝ (correlator G Δ i l A u) x (Insertion.Radial.angular x b c) =
      -fderiv ℝ (fun v => correlator G Δ i l A v x) u ((J b c).mulVec u) +
        correlator G Δ i l (A * J b c - J b c * A) u x := by
  have hd := moving_word (correlator_right hg hx hu hr i l A) b c
  have hp := inverse_turn_deriv_point b c u
  have he := varying_derivative hg hx i l (turn_deriv_polarization b c A) hp
    (by simpa using hu) (by simpa using hr)
  simp only [turn_zero, transpose_one, one_mul, mul_one, one_mulVec, map_neg] at he
  refine hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  simpa only [Real.one_rpow, one_mul, one_smul] using
    correlator_frame hg hx one_pos (turn_orthogonal b c r) hu (by simpa using hr) i l A

/-- The derivative of the internal magnetic point transforms as a
vector in the spatial index. -/
theorem rotation_magnet_derivative (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (a b c : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ (fun v => magnet G Δ i l v z) 0 (axis a)) x
        (Insertion.Radial.angular x b c) =
      (if a = b then fderiv ℝ (fun v => magnet G Δ i l v x) 0 (axis c) else 0) -
      (if a = c then fderiv ℝ (fun v => magnet G Δ i l v x) 0 (axis b) else 0) := by
  have hd := moving_word
    ((magnet_derivative_smooth hg hx i l (axis a)).differentiableAt (by simp)) b c
  let D := fderiv ℝ (fun v => magnet G Δ i l v x) 0
  have he := D.hasFDerivAt.comp_hasDerivAt 0 (inverse_turn_deriv_point b c (axis a))
  rw [J_axis, map_sub] at he
  have ht : Tendsto (fun r => frame 1 (turn b c r) x) (𝓝 0) (𝓝 x) := by
    simpa only [turn_zero, frame_one, one_smul] using
      (turn_deriv_frame b c x).continuousAt.tendsto
  have hf : ∀ᶠ r in 𝓝 (0 : ℝ),
      fderiv ℝ (fun v => magnet G Δ i l v (frame 1 (turn b c r) x)) 0 (axis a) =
        D ((turn b c r).transpose.mulVec (axis a)) := by
    filter_upwards [ht.eventually hx.eventually] with r hg'
    simpa only [Real.one_rpow, one_mul, one_smul] using
      magnet_derivative_frame hg hx hg' one_pos (turn_orthogonal b c r) i l (axis a)
  refine (hd.unique (he.congr_of_eventuallyEq hf)).trans ?_
  split_ifs <;> simp only [D, map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
