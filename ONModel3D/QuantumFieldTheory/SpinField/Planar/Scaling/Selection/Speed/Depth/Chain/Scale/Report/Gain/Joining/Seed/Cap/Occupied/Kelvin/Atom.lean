module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Law

/-! Specify the original two arrays at their point inputs, retaining all native units as well as the dilation of the reflected copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network Network.Flow
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Precision.Visit (vacant vacant_integral)
open Letter.Period.Magnetic.Initial (Separate)
open Letter.Period.Magnetic.Initial.Window (block emit fold fold_mul recursive OnPoints)
open Network.Flow.Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q b : ℝ} {n k : ℕ}
    {θ : Wide} {Δ : ℝ} (c : Point 2) (r : Spacing)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {K : Interaction.Kernel 2}
    {M : Letter.Period.Magnetic.Placement.Layout F u b n}
    {H : Letter.Period.Magnetic.Placement.Layout F u b k}
local notation "Poly" => Letter.Period.Magnetic.Initial.Polynomial q
local notation "Sample" => Letter.Period.Magnetic.Initial.Sample
local notation "physical" => Mobius.Table.value K
local notation "shifted" => opposite c r Δ

def tested (Δ : ℝ) (M : Letter.Period.Magnetic.Placement.Layout F u b n)
    (p : Fin n → Poly) (i : Fin n) :=
  (Letter.Period.Magnetic.Initial.Window.block (p i)).place Δ (M.scale i) (M.center i)

def AtPoints (g : Letter.Period.Magnetic.Initial.Layout F u q)
    (θ : Wide) (Δ : ℝ) (K : Interaction.Kernel 2)
    (M : Letter.Period.Magnetic.Placement.Layout F u b n)
    (H : Letter.Period.Magnetic.Placement.Layout F u b k)
    (φ : (Fin n → Mass F u) → (Fin k → Mass F u) → ℝ) : Prop :=
  ∀ (x : Fin n → Sample) (y : Fin k → Sample),
    (∀ i, Letter.Period.Magnetic.Initial.Good q (x i).2) →
    (∀ i, Letter.Period.Magnetic.Initial.Good q (y i).2) →
    φ (fun i => Slot.point θ (g.graph (x i))) (fun i => Slot.point θ (g.graph (y i))) =
      Mobius.Table.value K ((∏ i, emit g Δ (M.scale i) (M.center i) (x i)) *
        opposite c r Δ (∏ i, emit g Δ (H.scale i) (H.center i) (y i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
