module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Parcel
import Mathlib.Tactic.Linarith

/-! Use the higher quote in the lattice list estimate on each subset of rings. -/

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

variable {P₁ : ℝ}

theorem total_at (h : Scheme g H t θ) (hP : h.Allows P₁) (i : Position d) :
    Shield.Frontier.total (a.bundle i).lists (a.bundle i).q ≤ t^(-P₁) :=
  ((a.ring i).alerts_total s b₀ g.step (a.plan i) μ ϱ).trans
    ((h.price _ (h.depth c i)).trans hP.2)

theorem represents_at (h : Scheme g H t θ) (hP : h.Allows P₁) (i : Position d) :
    (ruler m n k i₀).Represents a.main (maskAt L s.length) g.m₀
      (p i.1).x (reach p d t i) (h.C*(P₁*log t)) a.hit (a.bundle i) := by
  intro S hS
  change Finset (c.LocalQuery L s.length ℓ k i₀ g.R i) at S
  obtain ⟨hi,ha,hp,hd⟩ := (a.ring i).choice_bounds g.step (a.plan i) hS
  exact ⟨_,parcel_at h hP a.covers (a.ring i) a.main hi ha hp hd,by rw [card_map]; rfl,a.read h i S⟩

set_option maxHeartbeats 1200000 in
theorem raw_at [IsProbabilityMeasure μ.law] (h : Scheme g H t θ) (hP : h.Allows P₁)
    (hp : Wide p) (S : Finset (Position d)) :
    moment μ.law (fun i => (a.bundle i).score) S ≤
      exp (rate p d t) * (t^(-P₁))^S.card := by
  have ht : 0 < t := (by norm_num : (0:ℝ) < 100).trans_le h.large
  have hk : k < rawLevel k i₀ c.top := by unfold rawLevel; omega
  exact MeshScale.unweighted (P₁ := P₁) (d := g.d) (B := a.bundle)
    (q := gain g.R g.s) g.step hk (gaps hp h.large) h.positive ht
    (Shield.Cascade.Placement.rate_nonneg p d h.large)
    (h.allowance h.large c k i₀ L) (a.represents_at h hP) (fun _ => rfl) (a.total_at h hP)
    (fun _ hb => a.stable hb) S

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
