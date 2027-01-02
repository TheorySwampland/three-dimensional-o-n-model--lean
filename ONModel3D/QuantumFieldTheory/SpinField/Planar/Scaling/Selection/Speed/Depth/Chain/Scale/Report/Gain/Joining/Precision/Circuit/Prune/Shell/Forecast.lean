module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Transfer
import Mathlib.Tactic.Linarith

/-! Estimate the product of the conditional forecasts with the same reduced volume charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale probeAt gain theta)
open Shield.Lattice.Scene (maskAt)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)
open Shield.Raw (Weight Draw hits Evidence)
open Shield.Raw.Gate (Bundle)
open Shield.Frontier (reading moment)
open Shield.Cascade.Placement (rate shell)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Real (exp)
open Chain.Scale.Report.Gain

variable [Fintype I] {ℓ : ℕ} {σ : Sensor L}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (Stage (Word B m × U))} {b₀ : U → B}
    {g : Menu ν m s.length η χ c₀} {i j : Position d} {c : Chart m n H t p d}
    {μ ϱ : Weight L.region (L.State B U)}

namespace Chart

variable [Nonempty B] [Nonempty U]

namespace Trails

variable (a : c.Trails s b₀ g ℓ k i₀ σ μ ϱ)

open Shield.Raw.Gate (Route ringLetters Recorded forecast predicted Floor)
open Shield.Cascade.Placement (Priced)

open Reflect.Readout (Reads)
open Shield.Frontier (Bounded)

variable {T : Finset Site} {X : (Site → B) → ℝ}

variable {P₁ α : ℝ}

def BufferQuoted (P₁ α : ℝ) (c : Chart m n H t p d) (μ : Weight L.region (L.State B U))
    (b₀ : U → B) (k i₀ : ℕ) (θ : ℝ) :=
  Shield.Cascade.Placement.BufferPriced c μ.law (fun i x => report c L b₀ k i₀ i x.2) P₁ θ α

set_option maxHeartbeats 800000 in
theorem buffered_reports [IsProbabilityMeasure μ.law] (h : Scheme g H t θ)
    (hq : BufferQuoted P₁ α (L := L) c μ b₀ k i₀ θ) (S : Finset (Position d)) :
    moment μ.law (fun i => predicted μ (short c L b₀ k i₀ i) (a.bundle i).score) S ≤
      exp (charge p d t α) * (t^(-P₁))^S.card := by
  choose f hf he hr using fun i => forecast μ (report c L b₀ k i₀ i) (a.bundle i).unit
  have hh := hq S f (fun i _ => hf i) (fun i _ => (he i).trans_le (a.one h i))
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  exact .of_forall fun x => prod_congr rfl fun i _ => hr i x

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
