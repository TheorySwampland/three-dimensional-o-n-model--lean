module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Word

/-! Expose the full pressure at the root of the tree. This uses the marginal only for the denominator and leaves all selected tests local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset hiding expect
open scoped Classical
open MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive weight)
open Reflect.Readout (expect)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {p : Experiment.PricesAt B m L.leaf}
omit [Fintype B] [Nonempty B] [MeasurableSingletonClass B] in
theorem full_pressure (ht : Positive T t) :
    (expect T.base (Translation.weight T t) : ℂ) = T.partition t := by
  simp only [Translation.Tilt.partition,Translation.scan,ht.real,integral_complex_ofReal,expect]

theorem price_root (H : Word B m → Law B) (K : Rules B m)
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val) :
    value (L := L) (entries T.base L.leaf) (fun i => topRule H K i.val)
      ((fun y : ↥L.leaf → Word B m => ∏ z, p.factor z (y z)) ∘ root) =
      expect T.base (Translation.weight T t) := by
  rw [exposed_root]
  exact (expect_word (V := L.leaf) (F := fun y => ∏ z, p.factor z (y z))
    (fun w => by rw [Precision.Chart.weight_eq ht hv,funext h]; rfl) T.base).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
