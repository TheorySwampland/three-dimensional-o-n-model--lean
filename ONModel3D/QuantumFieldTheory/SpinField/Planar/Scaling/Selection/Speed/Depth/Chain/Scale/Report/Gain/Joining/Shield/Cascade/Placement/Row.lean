module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Bundle

/-! Each letter in a selected shell uses only the annulus in its own translated coordinates. The grouped reader on every active leaf is the original magnetic sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}
open Frontier.Letter
open Experiment.Reading (groupedReader)

variable [Nonempty B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}

theorem Layout.row (a : Layout A s pos R h u₀ z₀)
    (hi : Stationary.Interior A n) (hd : ∀ k z, L.down k z = child m z)
    (hw : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (H : Word B m → Law B) (Δ : ℝ) (j : I) (w : ↥(shell (u₀ j) (z₀ j))) (b : B) :
    Measurable[info (region (R j) ∩ beyond 0 ((R j).val/8))] fun ω =>
      (signals P L H A (field Δ s (Letter.Packet.Field.Annulus.move (-(pos j)) ω)) (a.slot ⟨j,w⟩)).mass b := by
  have hm : Sum.inr (⟨(h j,w.val),a.present j w⟩ : ↥L.nodes) ∈ A :=
    (a.placed j w) ▸ (a.slot ⟨j,w⟩).property
  simp only [signals,a.placed,Physical.Cut.signal]
  exact (recenter hi hd hw he (pos j) s Δ (a.present j w)
    (TreeLaw.first_live hm) H b).mono (info_mono (a.located j w)) le_rfl

open Translation.Placement (Outer Decoder Index bundle tests finer install)
open Recovery.Smooth.Exterior.Ball (values)

omit [Nonempty B] in
theorem grouped {W : Reader B} {μ : FieldLaw 2} {Z : Finset Site}
    {o : Outer μ (groupedReader W Δ m) i n Z} {a : Decoder Index B}
    (ha : ∀ ω, a.law (values tests ω) = W.law ω)
    (hd : ∀ y hy ho, (o y hy ho).decoder = bundle Δ m a)
    (j : ℕ) (hj : j ≤ n) :
    ∀ z ∈ box j, ∀ ω, (regroup (finer Δ m 1 o a) m).read ω z =
      (groupedReader W Δ m).sensor.read ω z := by
  intro y hy ω
  rw [← Stationary.sensor_eq ha hd]
  exact dite_eq_right (fun h => h.2 (Critical.Cut.box_subset hj hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
