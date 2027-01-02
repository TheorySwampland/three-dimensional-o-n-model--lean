module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Meeting

import Mathlib.Tactic.FieldSimp

/-! Charge only earlier arrivals. A stopped site interacting with a later strict core must have been reached through an attached edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

open Precision.Circuit.Roster (Core coreSites)
variable {H : ℝ} {D : Finset Site}
local notation "W₀" => (width m : ℝ)

def unitCost (A : Finset L.Index) (j k : ℕ) (U : Finset Site) :=
  potential m j (j+k+1) (interest A (j+k+1)) U / (width m:ℝ)^(j+k)

def pending (A : Finset L.Index) (j n : ℕ) (U : Finset Site) :=
  ∑ k ∈ range n, unitCost A j k U

theorem unit_nonneg (k : ℕ) : 0 ≤ unitCost A j k U :=
  div_nonneg (sum_nonneg fun _ _ => high_nonneg) (pow_nonneg (Nat.cast_nonneg _) _)

theorem strict_count (hc : Core H J) (hH : 1 ≤ H) :
    ((U ∩ coreSites J (interest A (j+1))).card : ℝ) ≤
      J.card * unitCost A j 0 U := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  rw [unitCost,← mul_div_assoc,le_div_iff₀ (pow_pos hb _)]
  exact in_core hc hH j _ _

include hr ha in
theorem unit_step (hd : Linked H ((U ∪ sites A j).image (index 0 m)) D) (k : ℕ) :
    unitCost A (j+1) k ((U ∪ sites A j).image (index 0 m) ∪ D) ≤
      unitCost A j (k+1) U + D.card * H * (W₀⁻¹)^k := by
  have hl : j < j+1+k+1 := by omega
  have hb : 0 < W₀ := Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  have h := potential_step (V := sites A j) (Q := interest A (j+1+k+1)) hl m
    (fun _ hx => outside hr ha hl hx) hd
  rw [unitCost,unitCost,show j+(k+1) = j+1+k by omega]
  refine (div_le_div_of_nonneg_right h (pow_pos hb (j+1+k)).le).trans_eq ?_
  rw [add_div]
  congr 1
  rw [pow_add W₀ (j+1) k,inv_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
