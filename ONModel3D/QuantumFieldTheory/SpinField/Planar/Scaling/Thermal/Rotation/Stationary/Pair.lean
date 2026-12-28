module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift

/-! Translate both spatial arguments in a component covariance. Continuity
is inherited from the two-slot moment on vector Schwartz tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical OrderedPhase OrderedPhase.Rotation QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

variable {N : ℕ+} {P : FieldLaw N}

theorem direction_shift (z : Point 2) (b : SpinSpace N) (f : RealTest) :
    directionTest b (shiftProbe z f) = spatialShift (-z) (directionTest b f) := by
  apply SchwartzMap.ext
  intro x
  rw [directionTest_apply, shiftProbe_apply, spatialShift_apply, directionTest_apply,
    sub_eq_add_neg]

theorem stationary_of_moment_shift
    (hm : ∀ (x : Point 2) (f : Fin 2 → SpinTest N),
      mixedMoment P (fun i => spatialShift x (f i)) = mixedMoment P f)
    (b : SpinSpace N) : Stationary (fieldPair P b) := by
  intro z f g
  have ht := hm (-z) ![directionTest b f, directionTest b g]
  simpa only [mixedMoment, fieldPair, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, direction_shift] using ht

/-- The fixed test may have noncompact support. -/
theorem continuous_smear_of_moment
    (hm : Continuous fun f : Fin 2 → SpinTest N => mixedMoment P f)
    (b : SpinSpace N) (f : RealTest) : Continuous (smear (fieldPair P b) f) := by
  let v := directionTest b f
  let F (z : Point 2) : Fin 2 → SpinTest N := ![v, spatialShift (-z) v]
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact (continuous_spatialShift v).comp continuous_neg
  refine (hm.comp hc).congr fun z => ?_
  simp only [Function.comp_apply, mixedMoment, Fin.prod_univ_two, F, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, smear, fieldPair, direction_shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
