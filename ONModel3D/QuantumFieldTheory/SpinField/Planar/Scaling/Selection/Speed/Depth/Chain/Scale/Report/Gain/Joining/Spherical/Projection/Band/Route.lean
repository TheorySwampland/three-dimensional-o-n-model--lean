module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Each single-cell graph stays in its own parent. Propagate it
by the actual renewal and translate it between facet coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

variable {b n l : ℕ} {μ c K k : ℝ} {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p}

def route (n b : ℕ) (μ : ℝ) (l : ℕ) (v : W) :
    (Cell (n*b) → E) →L[ℝ] (Cell n → E) :=
  ContinuousLinearMap.pi fun y => ∑ i : Cell.Digit b, (move (shift μ y (y.child i))).comp
    ((X.arc l v).comp (ContinuousLinearMap.proj (y.child i)))

theorem route_apply (x : Cell (n*b) → E) (y : Cell n) :
    route X n b μ l v x y = ∑ i : Cell.Digit b,
      move (shift μ y (y.child i)) (X.arc l v (x (y.child i))) := by
  rw [route,ContinuousLinearMap.pi_apply,_root_.sum_apply]
  rfl

omit [FiniteDimensional ℝ (low Q Δ p)] in
theorem off (p : Choice b c k) (x : Cell n → ↥p.S → U) (y : Cell n) (i : Cell.Digit b)
    (hi : i ∉ p.S) : place (p.pick n) x (y.child i) = 0 := by
  apply place_off
  rintro ⟨⟨z,j⟩,he⟩
  have h : (z,j.val) = (y,i) := (Cell.split n b).injective
    (show Cell.split n b (z,j.val) = Cell.split n b (y,i) from he)
  have hj : j.val = i := congrArg Prod.snd h
  exact hi (hj ▸ j.property)

def supplyAt (n : ℕ) := bundle (fun _ : Cell n => X.m.S)
def readAt (n : ℕ) := bundle (fun _ : Cell n => X.m.Q)

theorem split {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p} (p : Choice b c k) (x : Cell n → ↥p.S → U) (y : Cell n)
    (h : Panel X l v L c K) :
    route X n b μ l v (supplyAt X _ (place (p.pick n) x)) y =
      ∑ i : ↥p.S, moved X l v L (shift μ y (y.child i.val)) (L (x y i)) := by
  let a := place (p.pick n) x
  let g (i : Cell.Digit b) := move (shift μ y (y.child i)) (X.arc l v (X.m.S (a (y.child i))))
  rw [route_apply]
  change (∑ i, g i) = _
  rw [← Finset.sum_subset (Finset.subset_univ p.S) (f := g) (by
    intro i _ hi
    unfold g a
    rw [off p x y i hi,map_zero,map_zero,map_zero]),← Finset.sum_coe_sort]
  refine sum_congr rfl fun i _ => ?_
  unfold g
  have he : a (y.child i.val) = x y i := place_on (p.pick n) x y i
  rw [he,h.place]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
