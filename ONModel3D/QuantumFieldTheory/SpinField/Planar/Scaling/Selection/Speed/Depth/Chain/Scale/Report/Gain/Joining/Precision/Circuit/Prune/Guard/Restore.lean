module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Cover

/-! Read a single annulus per gap. The two finite products agree after forgetting the unique position of each annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real (exp)
open scoped Classical

variable {t : ℝ}

open Recovery.Strong.Magnetic (info_mono)
open Reference Recovery.Letter
open Shield.Raw.Gate (recover)
open Noise (fine mapped)
open Division (Restores Moments)

variable {A : Type} [Fintype A] [Nonempty (A × Tag.Bits)] [MeasurableSpace (A × Tag.Bits)]
    [MeasurableSingletonClass (A × Tag.Bits)] {V : Reader (A × Tag.Bits)}
    {q : Letters (A × Tag.Bits)} {μ : FieldLaw 2} {δ η ρ D : ℝ}

theorem BufferPaid.guarded (hs : BufferPaid q t η ρ D)
    (hμ : Stress.ConformalLaw μ δ) (hq : V.sensor.draw μ = q)
    (hr : Restores μ (fun n => fine δ n V)) (hm : Moments μ)
    (ht : 100 ≤ t) (hη : 0 < η) : Guarded μ ht η ρ D := by
  intro I _ x r X hp hx hu hv
  let p := fun i => gapSpot ht (x i) (r i)
  let d := fun _ : I => 1
  have h₁ (i : Position d) : Measurable[info (annuli p t d i)] (X i.1) := by
    exact (hx i.1).mono (info_mono (gap_annuli ht x r i)) le_rfl
  have he := recover hr hm (fun n => (mapped hμ n V).trans hq) h₁
    (fun i => hu i.1) (fun i => hv i.1) hη (hs p d (gap_buffered ht x r hp))
  simpa [Shield.Frontier.moment,Shield.Frontier.reading,Position,d,p,Fintype.prod_sigma] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
