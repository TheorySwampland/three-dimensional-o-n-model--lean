module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Join
import Mathlib.Tactic.Linarith

/-! Every inspected query belongs to the active part of its annulus. Transport a whole local list to the common chart and retain its original count. -/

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

theorem from_visit (h : Scheme g H t θ) (f : c.RingScene ℓ k i₀ g.R i σ)
    {x : c.LocalQuery L N ℓ k i₀ g.R i}
    (hx : (2*c.u i:ℕ) ≤ dist (axis 1 (c.z i)) ((f.mesh r).center x)) :
    Active p d t i ((ruler m n k i₀).center L (source x.val)) := by
  have he := (ruler m n k i₀).confined f x
  rw [c.at_raw_level,MeshScale.axis_eq,mul_one] at he
  refine c.from_window h.wide h.sensor_bound h.large i he ?_
  have hh := mul_le_mul_of_nonneg_left hx
    ((ruler m n k i₀).positive (rawLevel k i₀ (c.depth i))).le
  change _ ≤ _ * dist _ (Shield.Lattice.point L ℓ _ (source x.val)) at hh
  rw [← MeshScale.offset,c.at_raw_level,MeshScale.axis_eq,mul_one] at hh
  exact hh

theorem parcel (h : Scheme g H t θ) (hb : c.Covers b)
    (f : c.RingScene ℓ k i₀ g.R i σ) (F : c.MainScene ℓ k i₀ g.minimum g.R b σ)
    (hi : ∀ x ∈ S, (2*c.u i:ℕ) ≤ dist (axis 1 (c.z i)) ((f.mesh r).center x))
    (ha : (S : Set _).Pairwise (f.mesh r).apart)
    (hp : (f.bookAt r g.m₀ (4*c.u i:ℕ) S).card ≤ g.width * S.card)
    (hd : g.speed * (4*c.u i:ℕ) ≤ S.card) :
    (ruler m n k i₀).Parcel F r g.m₀ (p i.1).x (reach p d t i)
      (h.C*(24*log t)) (S.map (inclusion h hb f F).send) := by
  refine (inclusion h hb f F).parcel r g.m₀ ?_ (c.radius_le k i₀ i)
    (c.span_le h.sensor_bound k i₀ i) (fun x _ => query_distance h f x)
    (fun _ hx => (from_visit h f (hi _ hx)).1) ha hp
    ((h.charge _ (h.depth c i)).trans hd)
  rw [← mul_assoc]
  exact c.span_le h.span_bound k i₀ i

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
