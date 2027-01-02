module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Finance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Account
import Mathlib.Tactic.Linarith

/-! Return from a common restart to the original raw rows. -/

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

open Carrier
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Sample Profile)
open NonGaussian
open Shield.Raw.Gate (Minimum Account probe Financed restart floorAt)
open Shield.Frontier.Letter.Physical.TreeLaw (Rules)
open Passage.Cover (Canonical)
open Reflect.Readout (Reads)

variable [Nonempty B] [Nonempty U] {ρ : Tier.Route B (Word B m)}
    {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b₀ G} {hν : IsFreeBoundaryState betaChi ν}
    {κ δ : ℝ} {a₀ : Sample B m} {x₀ : Profile ν ρ δ η a₀.depth}
    {K : Rules B m} {z : Site}

variable {P₁ α : ℝ}

set_option maxHeartbeats 2300000 in
theorem buffered_finance (h : Scheme g H t θ) (hP : h.Budget P₁ α) (hp : Buffered p d t)
    (a : c.Trails s b₀ g x₀.scale a₀.depth i₀ a₀.readers.pins ((a₀.restart ρ.kernel K).volume τ a₀.prices hν).weight ((a₀.restart ρ.kernel K).volume τ a₀.prices hν).base)
    (hq : Trails.BufferQuoted P₁ α (L := (a₀.layout.grow (a₀.depth+1))) c ((a₀.restart ρ.kernel K).volume τ a₀.prices hν).weight b₀ a₀.depth i₀ θ)
    (hf : ∀ i, Minimum ((a₀.raw ρ.kernel K).volume τ a₀.prices hν) (c.level i₀ i) (shell (c.u i) (c.z i)) κ) :
    Financed ((a₀.raw ρ.kernel K).volume τ a₀.prices hν) i₀ n (annuli p t d) κ (t^(-P₁)) (charge p d t α) := by
  intro T X hT hx
  have hM (i : Position d) : Minimum ((a₀.restart ρ.kernel K).volume τ a₀.prices hν) (c.level i₀ i) (shell (c.u i) (c.z i)) κ :=
    (hf i).trans (restart (a₀.restart ρ.kernel K) (reporting_nodes (a.ring i)))
  refine ⟨((a₀.restart ρ.kernel K).volume τ a₀.prices hν),restart (a₀.restart ρ.kernel K) (joint_nodes h a.ring hT),?_⟩
  exact Trails.buffered_account (rows := (a₀.restart ρ.kernel K).rows) (price := a₀.prices.atLayer) (Z := a₀.layout.leaf)
    (τ := τ) (k := a₀.depth) (hν := hν) a h hP hp hq hM hT hx

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
