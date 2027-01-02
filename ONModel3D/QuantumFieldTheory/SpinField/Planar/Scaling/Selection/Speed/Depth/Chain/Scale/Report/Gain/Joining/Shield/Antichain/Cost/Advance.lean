module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Request
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At one actual marked step the previously reserved cost decreases by the number of used letters. Only newly arrived support positions require additional payment. -/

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

open Acceleration.Register (Packet size)
open Turn.Draw (Marked)
variable {p : Marked} {Y I : Finset Site} {v : Finset (Finset Site)}
  {r u δ : ℝ}

open Turn.Draw (output)

def credit (J : Finset (Grid m)) (A : Finset L.Index) (N j : ℕ) (U : Finset Site) :=
  ((U ∩ sites A j).card : ℝ) + (J.card+1 : ℝ) * reserve J A N j U

def allowance (H : ℝ) (J : Finset (Grid m)) :=
  1 + (J.card+1 : ℝ) * rate H J

theorem credit_zero : credit J A N j ∅ = 0 := by
  simp [credit,reserve_empty]

theorem credit_nonneg (hc : Core H J) (hH : 1 ≤ H) : 0 ≤ credit J A N j U := by
  unfold credit
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (reserve_nonneg hc hH))

include hr ha in
theorem advance
    (hg : Acceleration.Register.Geometry m H r u δ) (hc : Core H J)
    (hb : 2 ≤ W₀) (hj : j < N) {S : Finset (Finset Site)}
    (hat : p ∈ Turn.Draw.attached m H S ((U ∪ sites A j).image (index 0 m)))
    (hp : Packet H p.1) (hv : v ⊆ p.1)
    (hY : Y = (U ∪ sites A j).image (index 0 m) ∪ output m p.2)
    (hI : I = Y ∩ required J A (j+1)) :
    ((changed (sites A j) U v).card : ℝ) + (coreSites J I).card +
      credit J A N (j+1) Y ≤ credit J A N j U + allowance H J * (size p.1:ℝ) := by
  have h₀ : ((changed (sites A j) U v).card : ℝ) ≤
      ((U ∩ sites A j).card:ℝ) + (size p.1:ℝ) := by
    exact_mod_cast changed_card (Y := sites A j) (U := U) hp hv
  have h₁ : ((coreSites J I).card:ℝ) ≤ (I.card:ℝ)*J.card := by
    exact_mod_cast core_card (I := I) (J := J)
  have h₂ : ((Y ∩ sites A (j+1)).card:ℝ) ≤ I.card := by
    rw [hI]
    exact Nat.cast_le.mpr (card_le_card fun _ hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_left _ (mem_inter.mp hx).2⟩)
  have h₃ : (I.card:ℝ) + reserve J A N (j+1) Y ≤
      reserve J A N j U + rate H J * size p.1 := by
    rw [hI,hY]
    refine (reserve_step hr ha hc hg.one hb hj (attached_linked hg hat hp)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (output_bound hg hp)) ?_) _)
    have hh := hg.positive
    unfold rate
    positivity
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (add_nonneg (Nat.cast_nonneg J.card) (zero_le_one : (0:ℝ) ≤ 1))
  unfold allowance credit
  linarith only [h₀,h₁,h₂,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
