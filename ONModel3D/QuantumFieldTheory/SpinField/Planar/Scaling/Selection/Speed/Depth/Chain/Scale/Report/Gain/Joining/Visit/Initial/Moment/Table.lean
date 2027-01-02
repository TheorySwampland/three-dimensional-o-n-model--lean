module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Cylinder

/-! The complete physical law of initial letters is read by its actual cylinder at this magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open MeasureTheory Critical Reference Network Network.Flow Finset
open Critical (Spacing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (View encoded integrate)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply Block)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open scoped Classical
variable {κ A : Type} {F : Frame κ} {u d : ℝ} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (θ : Wide) (o : F.Tables)

variable [Fintype A] (T : Reader A)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

include hμ in
theorem cylinder_initial {Y : A → Mass F u}
    (hy : Measures θ hA hu (Cylinder.read hA hu θ o (F.slice o θ.width))
      d μ Y T vacant.value) :
    T.initial μ = Cylinder.cylinder hA hp hu θ o (F.slice o θ.width) Y := by
  funext V x
  exact (T.sensor.draw_entries μ V x).symm.trans
    (pattern hμ hA hp hu θ o T hy ⟨V,x⟩).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
