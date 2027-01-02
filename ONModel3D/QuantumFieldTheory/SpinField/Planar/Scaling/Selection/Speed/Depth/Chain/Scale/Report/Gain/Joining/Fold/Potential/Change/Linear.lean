module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Transfer

/-! Use the actual common likelihood cutoff as a linear map on arbitrary layers, including uncentered fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Interior (sharp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [MeasurableSpace A]

def cut (p q : Letters A) : Layers A →ₗ[ℝ] Layers A where
  toFun := sharpen p q
  map_add' U V := by
    funext n x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box n) x <;>
      simp [sharpen,sharp,h]
  map_smul' a U := by
    funext n x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box n) x <;>
      simp [sharpen,sharp,h]

theorem sharpen_sub (p q : Letters A) (U V : Layers A) :
    sharpen p q (U-V) = sharpen p q U - sharpen p q V := map_sub (cut p q) U V

theorem sharpen_smul (p q : Letters A) (U : Layers A) (a : ℝ) :
    sharpen p q (a • U) = a • sharpen p q U := map_smul (cut p q) a U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
