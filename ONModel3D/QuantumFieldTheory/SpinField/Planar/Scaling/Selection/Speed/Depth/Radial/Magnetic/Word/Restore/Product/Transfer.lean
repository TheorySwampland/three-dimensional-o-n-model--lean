module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Trails
import Mathlib.Tactic.NormNum

/-! The transferred alarm reads the identical probe at every point of the sample space. The joint warning bound can therefore be applied to the original observations. -/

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

theorem read (h : Scheme g H t θ) (i : Position d)
    (S : Finset (c.LocalQuery L s.length ℓ k i₀ g.R i)) (x : Draw L.region (L.State B U)) :
    reading (S.map (inclusion h a.covers (a.ring i) a.main).send) a.hit x =
      (a.bundle i).read S x := by
  let e := (inclusion h a.covers (a.ring i) a.main).send
  change reading (S.map e) a.hit x = reading S
    (hits (probeAt (a.ring i) s b₀ g.step (maskAt L s.length) k g.d μ ϱ)
      (theta g.R)) x
  rw [reading,reading,Finset.prod_map]
  refine prod_congr rfl fun j _ => ?_
  have he := Shield.Lattice.probe_eq (ruler m n k i₀) (a.ring i) a.main s b₀ g.step
    (maskAt L s.length) k g.d μ ϱ (i := j) (j := e j) rfl
  unfold hit hits
  rw [he]

set_option maxHeartbeats 1050000 in
theorem represents (h : Scheme g H t θ) (i : Position d) :
    (ruler m n k i₀).Represents a.main (maskAt L s.length) g.m₀
      (p i.1).x (reach p d t i) (h.C*(24*log t)) a.hit (a.bundle i) := by
  intro S hS
  change Finset (c.LocalQuery L s.length ℓ k i₀ g.R i) at S
  obtain ⟨hi,ha,hp,hd⟩ := (a.ring i).choice_bounds g.step (a.plan i) hS
  exact ⟨_,parcel h a.covers (a.ring i) a.main hi ha hp hd,by rw [card_map]; rfl,a.read h i S⟩

set_option maxHeartbeats 1200000 in
theorem raw [IsProbabilityMeasure μ.law] (h : Scheme g H t θ)
    (hp : Wide p) (S : Finset (Position d)) :
    moment μ.law (fun i => (a.bundle i).score) S ≤
      exp (rate p d t) * (t^(-(24:ℝ)))^S.card := by
  have ht : 0 < t := (by norm_num : (0:ℝ) < 100).trans_le h.large
  have hk : k < rawLevel k i₀ c.top := by unfold rawLevel; omega
  exact MeshScale.unweighted (P₁ := 24) (d := g.d) (B := a.bundle)
    (q := gain g.R g.s) g.step hk (gaps hp h.large) h.positive ht
    (Shield.Cascade.Placement.rate_nonneg p d h.large)
    (h.allowance h.large c k i₀ L) (a.represents h) (fun _ => rfl) (a.total h)
    (fun _ hb => a.stable hb) S

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
