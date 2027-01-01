module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Result
import Mathlib.Tactic.Positivity

/-! A centered input is propagated by the actual translated band
operator. The singleton output keeps its scalar component for the
next pressure expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band



variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {V J W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (a : Projection.Section (Mass X.F u) V) (b : Projection.Section (low Q Δ p) J)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c K : ℝ} {v : Table.Map X.F.Tone} {L : J ≃L[ℝ] J}

open Tower

def widen (g : Tower.Gate a o) (hf : a.Fits b X.m.Q)
    (w : Band.Sector X a b n v L c K) (hk : 1 ≤ K) (z : Point 2) :
    First.Layer (Gate.send a o (deliver X n v z))
      (Gate.low a o (a.read b X.m.Q)) (Gate.rep a o (a.insert b X.m.S))
      L (Gate.price a o K) ((X.F.ratio.val^n)^(-d)) where
  A := o.pull.comp (w.raw z)
  read := g.project _ _ (hf.project X.m.project_S)
  low := g.action _ _ (w.raw_exact z)
  cost := (o.pull.opNorm_comp_le _).trans
    ((mul_le_mul_of_nonneg_left (w.raw_bound z) (norm_nonneg o.pull)).trans
      ((le_max_left ..).trans (le_max_right ..)))
  high := Gate.contract _ hf (zero_le_one.trans hk)
    ((Real.rpow_pos_of_pos (pow_pos X.F.ratio.property _) _).le) (w.raw_high z)

omit [FiniteDimensional ℝ J] in
theorem whole (g : Tower.Gate a o) (hf : a.Fits b X.m.Q)
    (w : Band.Sector X a b n v L c K) (hk : 1 ≤ K) (hm : (m:ℝ) = X.F.ratio.val^n) :
    Tower.Realizes m d c (Gate.price a o K)
      (Gate.low a o (a.read b X.m.Q)) (Gate.rep a o (a.insert b X.m.S))
      (fun z => Gate.send a o (deliver X n v z)) := by
  have ho : 1 ≤ Gate.price a o K := le_max_left ..
  refine Tower.realize (L := L) ho le_rfl ho
    (congrArg (fun b : ℝ => b^(-d)) hm.symm) ?_ fun z => ?_
  · intro y
    rw [one_mul,hm]
    exact L.symm.toContinuousLinearMap.le_of_opNorm_le w.inverse y
  exact ⟨widen X a b o g hf w hk z,
    fun hz => g.near (a.read b X.m.Q) (w.raw_apply z) (w.near z hz)⟩

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
