module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Observation

/-! Average the whole shell after conditioning on the same field. Its conditional mean remains a bounded local function of that shell. -/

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
open Equator.Rigid (normalizedLaw)
open Thermal.Bond.Single (preserves)
open Letter.Packet.Field
open Letter.Packet.Field.Plane (scales)
open Letter.Packet.Field.Annulus (move_zero move_add move_integral)
open Physical.Stationary (mean)

variable {Q : FieldLaw 2} (a₁ : Layout A s pos R h u₀ z₀)

def Layout.sample (a : Layout A s pos R h u₀ z₀) (P : Reference.Sensor Φ B)
    (H : Word B m → Law B) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ) (ω : Φ) :=
  (Law.array fun w => signals P L H A ω (a.slot ⟨i,w⟩)).mean f

def Layout.centered (a : Layout A s pos R h u₀ z₀) (P : Reference.Sensor Φ B)
    (H : Word B m → Law B) (Δ : ℝ) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ) (ω : Φ) :=
  a.sample P H i f (field Δ s (Letter.Packet.Field.Annulus.move (-(pos i)) ω))

theorem Layout.centered_local (a : Layout A s pos R h u₀ z₀)
    (hi : Stationary.Interior A n) (hd : ∀ k z, L.down k z = child m z)
    (hw : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (H : Word B m → Law B) (Δ : ℝ) (i : I) (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ) :
    Measurable[info (region (R i) ∩ beyond 0 ((R i).val/8))] (a.centered P H Δ i f) := by
  let _ : MeasurableSpace Φ := info (region (R i) ∩ beyond 0 ((R i).val/8))
  unfold centered sample Law.mean
  refine measurable_fun_sum _ fun y _ => Measurable.mul ?_ measurable_const
  exact measurable_fun_prod _ fun w _ => a.row hi hd hw he H Δ i w (y w)

theorem Layout.centered_range (a : Layout A s pos R h u₀ z₀)
    (P : Reference.Sensor Φ B) (H : Word B m → Law B) (Δ : ℝ) (i : I)
    {f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) (ω : Φ) :
    a.centered P H Δ i f ω ∈ Set.Icc (0:ℝ) 1 := by
  unfold centered sample
  exact ⟨Law.mean_nonneg _ (fun v => (hf v).1),
    (Law.mean_mono _ (fun v => (hf v).2)).trans_eq (Law.mean_const _ 1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
