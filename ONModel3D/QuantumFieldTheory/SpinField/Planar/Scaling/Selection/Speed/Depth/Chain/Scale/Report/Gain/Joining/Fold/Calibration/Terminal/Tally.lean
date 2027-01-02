module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost
import Mathlib.Tactic.Linarith

/-! Count the sites of the terminal layout, including its initial slot, once against the actual degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow tax_nonneg)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Fair (SlotIndex degree volume)
open Frozen.Native (slots start)

variable {L : Finset SlotIndex} {p : ℕ}

theorem slot_card (S : Finset Site) (L : Finset SlotIndex) :
    ∑ i ∈ slots S L, (i.2.card:ℝ) ≤ S.card + (degree L:ℝ) := by
  unfold slots degree
  rw [Nat.cast_sum]
  by_cases h : Frozen.Native.start S ∈ L
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [sum_insert h]
  exact le_rfl

theorem charge_count (hp : S.card ≤ p) (W : Finset Site) (L : Finset SlotIndex) :
    ((W.card:ℝ)+2*degree L) + ∑ i ∈ slots (S ∪ W) L, (i.2.card:ℝ) ≤
      p + 3*((W.card:ℝ) + degree L) := by
  have hu : ((S ∪ W).card:ℝ) ≤ p + (W.card:ℝ) := by
    exact_mod_cast (card_union_le S W).trans (Nat.add_le_add hp le_rfl)
  linarith only [slot_card (S ∪ W) L,hu,Nat.cast_nonneg (α := ℝ) W.card]

open Real (exp)

theorem charge_exp (hp : S.card ≤ p) (W : Finset Site) (L : Finset SlotIndex)
    (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    exp θ * exp (d*(((W.card:ℝ)+2*degree L)+∑ i ∈ slots (S ∪ W) L, (i.2.card:ℝ))) ≤
      exp (θ+d*p) * exp ((3*d)*((W.card:ℝ)+degree L)) := by
  rw [← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left (charge_count hp W L) hd])

theorem origin_charge (n : ℕ) (W : Finset Site) (L : Finset SlotIndex)
    {α γ ρ d : ℝ} (hα : 0 ≤ α)
    (h : d ≤ γ*((n:ℝ)+1) + ρ*((W.card:ℝ)+volume L)) :
    1 + α*d ≤ (1+max 0 (α*γ))*((n:ℝ)+1) + (α*ρ)*((W.card:ℝ)+volume L) := by
  have h₁ := mul_le_mul_of_nonneg_left h hα
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (α*γ))
    (add_nonneg (Nat.cast_nonneg n) zero_le_one)
  linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
