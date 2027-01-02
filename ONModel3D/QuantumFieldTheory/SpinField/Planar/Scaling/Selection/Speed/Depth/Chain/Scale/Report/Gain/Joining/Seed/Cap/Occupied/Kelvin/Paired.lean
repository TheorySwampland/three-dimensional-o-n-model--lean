module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Exchange

/-! The physical two-chart identity for arbitrary compact magnetic polynomials follows from the same ordinary point tests on both retained layouts. -/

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

variable {m R N : ℕ} {v : Site} {B : ℝ}
    (hM : Occupied.Exterior.Inside (Mirror.exterior m R v N) B M)
    (hH : Occupied.Exterior.Inside (Mirror.exterior m R v N) B H)
    (hq : q ≤ u)
local notation "c₀" => anchor v N
local notation "r₀" => size m R N

variable {φ : (Fin n → Mass F u) → (Fin k → Mass F u) → ℝ}
open Letter.Period.Magnetic.Initial.Window (compact)

theorem paired {μ : FieldLaw 2}
    (hs : Mobius.Table.Symmetric K) (hp : RepresentsCompactMoments μ K)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hf : ∀ y, Separate (fun x => φ x y)) (hh : ∀ x, Separate (φ x))
    (he : AtPoints c₀ r₀ g θ Δ K M H φ) (p : Fin n → Poly) (d : Fin k → Poly) :
    φ (fun i => (p i).mass g hw) (fun j => (d j).mass g hw) =
      Mirror.pair μ Δ m R v N (Mirror.polynomial Δ hM hq p)
        (Mirror.polynomial Δ hH hq d) := by
  have hd := tested_clear hH hq d Δ
  rw [arrays c₀ r₀ hw hf hh he p d hd]
  refine (fold_pair_field _ _ hs hp ?_ ?_).trans ?_
  · exact fun i => (Letter.Period.Magnetic.Initial.Window.compact (p i)).place Δ (M.scale i) (M.center i)
  · exact fun i => Clear.compact c₀ r₀ Δ (hd i)
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg₂ (· * ·) (original hM hq p Δ ω).symm (reversed hH hq d Δ ω).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
