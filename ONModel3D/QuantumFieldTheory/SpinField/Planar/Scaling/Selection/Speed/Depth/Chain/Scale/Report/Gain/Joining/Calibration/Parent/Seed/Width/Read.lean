module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width

/-! At the reference point both widths read the identical ladder and exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Recovery (reprice)
open Joint.Change (exterior exterior_apply)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val)
    (hθ : θ.val ≤ 1/10)

local notation "R" => reprice (F := X.F) (le_refl u) hw
local notation "Y" => X.atWidth θ hθ

theorem table :
    High.table X.m.a X.o η X.base = High.table X.m.a X.o θ (X.F.slice X.o θ.width) := by
  apply Table.ext
  rintro ⟨n,i,j⟩
  rw [High.Supply.base,← Slot.atLevel_entry,← Slot.atLevel_entry,
    High.table_entry X.stable X.valid.paid,High.table_entry X.stable X.valid.paid]

theorem observe (O : Family) (x : Mass X.F u) :
    Symmetry.Cube.probe X.h X.o O (R x) = Symmetry.Cube.probe (Y).h X.o O x :=
  Experiment.Price.repriced X.h (Y).h hw ((X.stable η).trans (X.stable θ).symm) O x

theorem outer (x : Mass X.F u) :
    exterior X.F X.h X.o X.base (R x) = exterior X.F (Y).h X.o (Y).base x := by
  funext i
  erw [exterior_apply,exterior_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * X.F.ends.left i j) (observe X hw hθ (X.F.topWord j Frame.unit.2) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
