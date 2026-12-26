module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law

/-! The two outer pairs and the two mediators occupy disjoint shells.
Each individual pair also has distinct legs, so its four-point reading
uses the physical table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling.Collision Estimate
open Gram (physical f)

variable {H p s t q : ℝ} {P T U Q : Pair}

theorem distinct (hP : Shell H p P) (hT : Shell H s T) (hU : Shell H t U) (hQ : Shell H q Q)
    (hps : Gap H p s) (hst : Gap H s t) (htq : Gap H t q) : Gram.Distinct P Q T U := by
  have hpt := hst.left hP.base hP.pos (hps.le hP.base hP.pos)
  have hpq := htq.left hP.base hP.pos (hpt.le hP.base hP.pos)
  have hsq := htq.left hT.base hT.pos (hst.le hT.base hT.pos)
  refine ((apart hP hQ hpq).nodup hP.sep hQ.sep).append
    ((apart hT hU hst).nodup hT.sep hU.sep) ?_
  change (ends P ++ ends Q).Disjoint (ends T ++ ends U)
  rw [List.disjoint_append_left, List.disjoint_append_right, List.disjoint_append_right]
  exact ⟨⟨(apart hP hT hps).disjoint, (apart hP hU hpt).disjoint⟩,
    ⟨(apart hT hQ hsq).disjoint.symm, (apart hU hQ htq).disjoint.symm⟩⟩

theorem pair_value (ν : State) (z : UnitFn) (hP : Shell H p P) (hQ : Shell H q Q) :
    f (physical ν z) P Q = value ν z P Q := by
  rw [value, Quad.F, ite_eq_right (not_or.mpr ⟨hP.sep, hQ.sep⟩)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
