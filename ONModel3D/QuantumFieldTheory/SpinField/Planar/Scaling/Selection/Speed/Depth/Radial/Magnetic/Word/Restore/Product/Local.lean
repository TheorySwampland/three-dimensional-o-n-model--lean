module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Scheme
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Occupy
import Mathlib.Tactic.Linarith

/-! Use the local scene for each physical annulus and one scene above the whole arrangement. Every local query is admitted in the upper scene. -/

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

abbrev RingScene (c : Chart m n H t p d) (ℓ k i₀ R : ℕ) (i : Position d) (σ : Sensor L) :=
  Scene L ℓ (rawLevel k i₀ (c.depth i)) (4*c.u i) R (axis 1 (c.z i)) σ

abbrev MainScene (c : Chart m n H t p d) (ℓ k i₀ w R : ℕ) (b : Site) (σ : Sensor L) :=
  Scene L ℓ (rawLevel k i₀ c.top) w R (axis 1 b) σ

abbrev LocalQuery (c : Chart m n H t p d) (L : Layout m)
    (N ℓ k i₀ R : ℕ) (i : Position d) :=
  Query L N ℓ (rawLevel k i₀ (c.depth i)) (4*c.u i) R (axis 1 (c.z i))

theorem query_distance (h : Scheme g H t θ) (f : c.RingScene ℓ k i₀ g.R i σ)
    (x : c.LocalQuery L N ℓ k i₀ g.R i) :
    dist (p i.1).x ((ruler m n k i₀).center L (source x.val)) ≤ 5*reach p d t i := by
  have he := (ruler m n k i₀).confined f x
  rw [c.at_raw_level,MeshScale.axis_eq,mul_one] at he
  exact c.inside_window h.wide h.sensor_bound h.large i he

theorem inclusion (h : Scheme g H t θ) (hb : c.Covers b)
    (f : c.RingScene ℓ k i₀ g.R i σ) (F : c.MainScene ℓ k i₀ g.minimum g.R b σ) :
    (ruler m n k i₀).Inclusion f F N := by
  refine ⟨?_,c.raw_le g.positive h.wide h.large i k i₀,
    c.local_scale h.wide h.large i k i₀,?_⟩
  · exact_mod_cast (show 2 ≤ g.minimum from (by decide : 2 ≤ 4).trans g.lower)
  intro x
  rw [c.at_raw_level,MeshScale.axis_eq,mul_one]
  exact hb _ _ (query_distance h f x)

omit [Fintype I] in
theorem gaps (hp : Wide p) (ht : 100 ≤ t) :
    MeshScale.Gaps (fun i : Position d => (p i.1).x) (reach p d t) :=
  fun _ _ hij _ _ hx hx' hy hy' => Active.apart hp ht ⟨hx,hx'⟩ ⟨hy,hy'⟩ hij

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
