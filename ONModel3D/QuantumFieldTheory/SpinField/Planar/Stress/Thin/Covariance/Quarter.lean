module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PairMotion

/-! # Smoothed covariances and quarter turns

The rotation through π/2 is a product of an axial and a face diagonal
reflection. This uses exactly the mirrors in the real moment data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror CubicLabel coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    shiftProbe shiftProbe_apply planeRotation coordinatePlaneRotation_mulVec_left
    coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other)

variable {N : ℕ+} {μ : FieldLaw N}

theorem even (h : Wick.MomentData μ) (b : SpinSpace N) (r : ℝ) (hr : 0 < r) (x : Point 2) :
    smoothed (fieldPair μ b) r hr (-x) = smoothed (fieldPair μ b) r hr x := by
  let f := cubicBump r hr
  have hs := (stationary h b).pair_shift f x 0
  have hz : shiftProbe 0 f = f := by ext y; rw [shiftProbe_apply, sub_zero]
  rw [zero_sub, hz, fieldPair_symm] at hs
  exact hs.symm

private theorem flip_bump (w : Wick.Normal) (r : ℝ) (hr : 0 < r) (x : Point 2) :
    cubicBump r hr (w.mirror.reflect x) = cubicBump r hr x := by
  cases w with
  | axis i =>
    rw [Wick.Normal.mirror, ← CubicLabel.coordinate_pointEquiv i, cubicBump_invariant]
  | diagonal i j hij =>
    rw [Wick.Normal.mirror, ← CubicLabel.negativeDiagonal_pointEquiv i j hij, cubicBump_invariant]

theorem mirror_smoothed (h : Wick.MomentData μ) (b : SpinSpace N) (w : Wick.Normal)
    (r : ℝ) (hr : 0 < r) (x : Point 2) :
    smoothed (fieldPair μ b) r hr (w.mirror.reflect x) = smoothed (fieldPair μ b) r hr x := by
  let f := cubicBump r hr
  have hf : w.mirror.reflectTest f = f := by
    ext y
    unfold f
    rw [FieldMirror.reflectTest_apply,flip_bump]
  have hg : w.mirror.reflectTest (shiftProbe (w.mirror.reflect x) f) = shiftProbe x f := by
    ext y
    rw [FieldMirror.reflectTest_apply,shiftProbe_apply,← map_sub,shiftProbe_apply]
    unfold f
    rw [flip_bump]
  exact (both_reflected h b w f (shiftProbe (w.mirror.reflect x) f)).symm.trans
    (congrArg₂ (fieldPair μ b) hf hg)

theorem quarter (h : Wick.MomentData μ) (b : SpinSpace N) (r : ℝ) (hr : 0 < r)
    (i j : Fin 3) (hij : i ≠ j) (x : Point 2) :
    smoothed (fieldPair μ b) r hr ((planeRotation i j (Real.pi / 2)).mulVec x) =
      smoothed (fieldPair μ b) r hr x := by
  refine Eq.trans ?_ ((mirror_smoothed h b (.axis j) r hr _).trans
    (mirror_smoothed h b (.diagonal i j hij) r hr x))
  apply congrArg (smoothed (fieldPair μ b) r hr)
  change _ = (coordinateFieldMirror j).reflect ((coordinateFieldMirror j).reflect
    ((diagonalFieldMirror i j hij).reflect ((coordinateFieldMirror j).reflect x)))
  rw [(coordinateFieldMirror j).reflect_involutive _]
  funext k
  change _ = planeFlip j x ((Equiv.swap i j) k)
  rcases eq_or_ne k i with rfl | hki
  · simp [planeRotation, coordinatePlaneRotation_mulVec_left hij, planeFlip_apply]
  rcases eq_or_ne k j with rfl | hkj
  · simp [planeRotation, coordinatePlaneRotation_mulVec_right hij, planeFlip_apply, hij]
  · simp [planeRotation, coordinatePlaneRotation_mulVec_other hki hkj, planeFlip_apply,
      Equiv.swap_apply_of_ne_of_ne hki hkj, hkj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
