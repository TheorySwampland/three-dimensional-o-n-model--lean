module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Leaf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Grouped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The physical leaf laws in a central chart agree with the repeated
fine sensor. Other leaf laws depend on exterior spins only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine group grouped grouped_mass child)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed (IsBoundedObservable)
open Joining.Experiment (Layout Rows Prices)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m L R : ℕ} {v : Site} {D : Layout m}
    {P : Sensor A 0 L} {r : Rows D A} {p : Prices D A}

def reverse (m L : ℕ) (v : Site) :=
  StatisticalMechanics.shift (N := 2) (-(Block.center 0 L (Block.width m • v)))

theorem reverse_shift (m L : ℕ) (v : Site) (σ : Ω) :
    reverse m L v (Reading.shift m L v σ) = σ := by
  funext i
  simp only [reverse,Reading.shift,StatisticalMechanics.shift,add_neg_cancel_left]

structure Plane (r : Rows D A) (P : Sensor A 0 L) (v : Site) (R : ℕ) : Prop where
  room : ∀ i ∈ box R, v + i ∈ D.leaf
  inner : ∀ (i : ↥(box R)) d (σ : Ω), r.sensor (place room i) d
    (LayerBridge.Exterior.read D.region σ) =
      P.read (Reading.shift m L v σ) (child m i.val d)
  remote : ∀ z ∈ outside (place room), ∀ d (σ τ : Ω),
    (∀ w, Block.index 0 L w ∉ box (combine R m) → σ w = τ w) →
    r.sensor z d (LayerBridge.Exterior.read D.region (reverse m L v σ)) =
      r.sensor z d (LayerBridge.Exterior.read D.region (reverse m L v τ))

namespace Plane

variable (h : Plane r P v R)

theorem remote_eq (p : Prices D A) (c : ℝ) (σ τ : Ω)
    (he : ∀ w, Block.index 0 L w ∉ box (combine R m) → σ w = τ w) :
    outer r p (place h.room) c (reverse m L v σ) =
    outer r p (place h.room) c (reverse m L v τ) := by
  refine congrArg (· / c) (prod_congr rfl fun z hz => ?_)
  have hc : cell r (reverse m L v σ) z = cell r (reverse m L v τ) z :=
    congrArg Law.array (funext fun d => h.remote z hz d σ τ he)
  rw [hc]

variable [Nonempty A]

omit [Nonempty A] in
theorem word_mass (σ : Ω) (x : Word (Word A m) R) :
    (∏ i, (cell r σ (place h.room i)).mass (x i)) =
      P.weight (Angle.flat x) (Reading.shift m L v σ) := by
  have hm := grouped_mass P (Reading.shift m L v σ) (Angle.flat x)
  rw [show group A R m (Angle.flat x) = x from (group A R m).apply_symm_apply x] at hm
  rw [← hm]
  refine prod_congr rfl fun i _ => ?_
  have he : cell r σ (place h.room i) = (grouped P m).read (Reading.shift m L v σ) i.val :=
    congrArg Law.array (funext fun d => h.inner i d σ)
  exact congrArg (fun q : Law (Word A m) => q.mass (x i)) he

theorem word_factor (p : Prices D A) (x : Word (Word A m) R) :
    (∏ i, p.factor (place h.room i) (x i)) =
    Real.exp (Angle.tilt (fun z => logWeight p (v+z)) R x) := by
  rw [Angle.tilt,← sum_coe_sort,Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Carrier.extend,dite_eq_left i.property]
  exact (exp_logWeight p (place h.room i) (x i)).symm

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract
end
