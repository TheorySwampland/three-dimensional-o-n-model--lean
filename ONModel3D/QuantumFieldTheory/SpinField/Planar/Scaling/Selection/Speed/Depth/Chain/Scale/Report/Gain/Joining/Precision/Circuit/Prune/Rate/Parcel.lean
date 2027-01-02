module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Scheme
import Mathlib.Tactic.Linarith

/-! Keep the original annulus and list when increasing the local cost bound. -/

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

open Shield.Lattice (Scene Query axis MeshScale)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)

variable [Fintype I] {ℓ : ℕ} {b : Site} {σ : Sensor L}
    {g : Menu ν m N η χ c₀} {i : Position d} {c : Chart m n H t p d}

namespace Chart

variable {f : c.RingScene ℓ k i₀ g.R i σ}
    {F : c.MainScene ℓ k i₀ g.minimum g.R b σ} {r : Issue L N → Prop}
    {S : Finset (c.LocalQuery L N ℓ k i₀ g.R i)}

variable {P₁ : ℝ}

theorem parcel_at (h : Scheme g H t θ) (hP : h.Allows P₁) (hb : c.Covers b)
    (f : c.RingScene ℓ k i₀ g.R i σ) (F : c.MainScene ℓ k i₀ g.minimum g.R b σ)
    (hi : ∀ x ∈ S, (2*c.u i:ℕ) ≤ dist (axis 1 (c.z i)) ((f.mesh r).center x))
    (ha : (S : Set _).Pairwise (f.mesh r).apart)
    (hp : (f.bookAt r g.m₀ (4*c.u i:ℕ) S).card ≤ g.width * S.card)
    (hd : g.speed * (4*c.u i:ℕ) ≤ S.card) :
    (ruler m n k i₀).Parcel F r g.m₀ (p i.1).x (reach p d t i)
      (h.C*(P₁*log t)) (S.map (inclusion h hb f F).send) := by
  refine (inclusion h hb f F).parcel r g.m₀ ?_ (c.radius_le k i₀ i)
    (c.span_le h.sensor_bound k i₀ i) (fun x _ => query_distance h f x)
    (fun _ hx => (from_visit h f (hi _ hx)).1) ha hp
    ((hP.1 _ (h.depth c i)).trans hd)
  rw [← mul_assoc]
  exact c.span_le h.span_bound k i₀ i

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
