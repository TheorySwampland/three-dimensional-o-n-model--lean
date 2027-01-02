module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick.Selected

/-! Control all products of private shell averages by the estimate for separated true balls. -/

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

open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Wide)
open Real (exp)

variable {d : I → ℕ} {p : I → Spot}
    {δ : Position d → Spacing} {k u₁ : Position d → ℕ} {v : Position d → Site}
    {t D ε : ℝ}

theorem Layout.bound
    (a : Layout A s (fun z : Position d => (p z.1).x) δ k u₁ v)
    (hq : Radial.System Q Δ) (h₀ : Pick.Allowed (normalizedLaw Q) t D ε)
    (ht : 100 ≤ t) (hw : Wide p)
    (hR : ∀ z, (δ z).val = 10*Depth.Radial.Magnetic.Word.Restore.Product.reach p d t z)
    (hi : Stationary.Interior A n) (hd : ∀ k z, L.down k z = child m z)
    (hW : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (S : Finset (Position d))
    (f : ∀ i, (↥(shell (u₁ i) (v i)) → B) → ℝ)
    (hf : ∀ i, Measurable (a.sample P H i (f i)))
    (hr : ∀ i ∈ S, ∀ y, f i y ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ S, mean P (normalizedLaw Q) H (a.only i)
      (fun y => f i (fun w => y (a.entry i w))) ≤ exp (-(t^ε))) :
    mean P (normalizedLaw Q) H A (fun y => ∏ i ∈ S, f i (fun w => y (a.slot ⟨i,w⟩))) ≤
      t ^ (-(D*(S.card:ℝ))) := by
  rw [a.chosen hq S f hf]
  refine h₀ (R := δ) (f := fun z => a.centered P H Δ z (f z))
    ⟨ht,hR,fun i _ => a.centered_local hi hd hW he H Δ i (f i),
      fun i h => a.centered_range P H Δ i (hr i h)⟩ hw ?_
  exact fun i h => (a.single hq i (f i) (hf i)).trans_le (hm i h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
