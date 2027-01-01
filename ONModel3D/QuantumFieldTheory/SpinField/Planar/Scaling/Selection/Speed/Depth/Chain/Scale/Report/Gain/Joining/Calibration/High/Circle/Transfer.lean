module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Project

/-! A finite-dimensional return matrix is read from the two
neighboring levels of the very same past history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

variable {P : Line V →L[ℝ] U} {S : U →L[ℝ] E} {b : E →L[ℝ] Line V}
    {Z : Line V →L[ℝ] Line V}

def now (P : Line V →L[ℝ] U) (b : E →L[ℝ] Line V) (S : U →L[ℝ] E) :
    U →L[ℝ] U := P.comp (b.comp S)

def previous (P : Line V →L[ℝ] U) (b : E →L[ℝ] Line V) (S : U →L[ℝ] E) :
    U →L[ℝ] U := P.comp ((delay 1).comp (b.comp S))

def start (P : Line V →L[ℝ] U) (b : E →L[ℝ] Line V) (S : U →L[ℝ] E) :
    E →L[ℝ] U := ((now P b S)⁻¹ʳ).comp (P.comp b)

def transfer (P : Line V →L[ℝ] U) (b : E →L[ℝ] Line V) (S : U →L[ℝ] E) :
    U →L[ℝ] U := (previous P b S)⁻¹ʳ * now P b S

theorem start_eq (h : IsUnit (now P b S)) (x : E) :
    P (b (S (start P b S x))) = P (b x) :=
  congrArg (fun A : U →L[ℝ] U => A (P (b x))) (Ring.mul_inverse_cancel _ h)

theorem transfer_eq (h : IsUnit (previous P b S)) (z : U) :
    P (delay 1 (b (S (transfer P b S z)))) = P (b (S z)) :=
  congrArg (fun A : U →L[ℝ] U => A (now P b S z)) (Ring.mul_inverse_cancel _ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
