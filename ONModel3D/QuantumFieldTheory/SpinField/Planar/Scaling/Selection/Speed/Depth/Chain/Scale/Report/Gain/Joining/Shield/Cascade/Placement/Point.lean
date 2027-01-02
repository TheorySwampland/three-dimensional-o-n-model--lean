module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Single

/-! Small probability in the actually restarted volume gives the required small one-ring mass in the normalized field. -/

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
open Filter StatisticalMechanics NonGaussian Carrier
open Stationary.Measured (Compared request slack allowance)
open Real (exp)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} {X : Ω → L.Index → B}
    {t χ V P₁ θ ε α γ : ℝ}

open Stationary.Measured (allowance_pos allowance_limit)

variable {Y : ∀ i, Ω → ↥(shell (u₀ i) (z₀ i)) → B}

theorem Layout.point (a : Layout A s pos R h u₀ z₀)
    (i : I) (hy : ∀ x w, X x (a.slot ⟨i,w⟩).val = Y i x w)
    (hm : Meter ν₀ X P (normalizedLaw Q) H (a.only i) (allowance θ) χ 1 θ)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hθ : 0 < θ)
    (f : (↥(shell (u₀ i) (z₀ i)) → B) → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (he : (∫ x, f (Y i x) ∂ν₀) ≤ θ) :
    mean P (normalizedLaw Q) H (a.only i) (fun y => f (fun w => y (a.entry i w))) ≤ 3*θ := by
  have ht := hm (fun y => f (fun w => y (a.entry i w))) (fun _ => hf _)
  refine ht.single (allowance_pos hθ).le hχ.le hχ' (allowance_limit θ) ?_
  exact Eq.trans_le (integral_congr_ae (.of_forall fun x => congrArg f (funext (hy x)))) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
