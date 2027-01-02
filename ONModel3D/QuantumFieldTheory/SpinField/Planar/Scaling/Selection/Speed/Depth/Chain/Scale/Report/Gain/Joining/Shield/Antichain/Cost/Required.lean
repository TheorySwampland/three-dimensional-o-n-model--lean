module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Sum

import Mathlib.Tactic.Linarith

/-! Only stops and central child inputs of a future requested parent need retained letters. Their total number over all levels is bounded by the original attached cardinalities. -/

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

def required (J : Finset (Grid m)) (A : Finset L.Index) (j : ℕ) :=
  sites A j ∪ coreSites J (interest A (j+1))

def rate (H : ℝ) (J : Finset (Grid m)) := 1 + J.card * (2*H)

def reserve (J : Finset (Grid m)) (A : Finset L.Index) (N j : ℕ) (U : Finset Site) :=
  ((U ∩ interest A j).card:ℝ) + J.card*pending A j (N-j+1) U -
    (U ∩ required J A j).card

theorem reserve_empty : reserve J A N j ∅ = 0 := by
  simp [reserve,pending,unitCost,potential_empty]

theorem due (hc : Core H J) (hH : 1 ≤ H) :
    ((U ∩ required J A j).card:ℝ) ≤ ((U ∩ sites A j).card:ℝ) +
      J.card * unitCost A j 0 U := by
  rw [required,inter_union_distrib_left]
  refine le_trans (b := (((U ∩ sites A j).card +
    (U ∩ coreSites J (interest A (j+1))).card : ℕ):ℝ)) (Nat.cast_le.mpr (card_union_le ..)) ?_
  rw [Nat.cast_add]
  exact add_le_add_right (strict_count hc hH) _

theorem reserve_nonneg (hc : Core H J) (hH : 1 ≤ H) : 0 ≤ reserve J A N j U := by
  refine sub_nonneg.mpr ((due hc hH).trans (add_le_add ?_ ?_))
  · exact Nat.cast_le.mpr (card_le_card fun _ hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,stops_inside (mem_inter.mp hx).2⟩)
  exact mul_le_mul_of_nonneg_left (head_le _) (Nat.cast_nonneg _)

include hr ha in
theorem reserve_step (hc : Core H J) (hH : 1 ≤ H) (hb : 2 ≤ W₀) (hj : j < N)
    (hd : Linked H ((U ∪ sites A j).image (index 0 m)) D) :
    let V := (U ∪ sites A j).image (index 0 m) ∪ D
    ((V ∩ required J A (j+1)).card:ℝ) + reserve J A N (j+1) V ≤
      reserve J A N j U + rate H J * D.card := by
  let Y := (U ∪ sites A j).image (index 0 m) ∪ D
  have h₀ : ((Y ∩ interest A (j+1)).card:ℝ) + (U ∩ sites A j).card ≤
      ((U ∩ interest A j).card:ℝ) + D.card := by
    exact_mod_cast carry_count (U := U) (j := j) hr ha D
  have h₁ := mul_le_mul_of_nonneg_left
    (pending_step hr ha hd hb hH (N-j)) (Nat.cast_nonneg J.card)
  have h₂ := due (A := A) (U := U) (j := j) hc hH
  dsimp only [reserve,rate]
  rw [show N-(j+1)+1 = N-j by omega]
  unfold Y at h₀
  linarith only [h₀,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
