module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Receive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common cubic bound for the mixed probabilities at all
radii through the next box, uniform over the input letter law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (log exp)
open Meet.Taylor (loss)
open Tier (Route)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A U : Type} [Fintype A] [Fintype U] {m n N s k : ℕ} {κ d D c C L M : ℝ}

theorem box_size (h : n ≤ N+1) : ((box n).card:ℝ) ≤ 27*(1+(N:ℝ))^3 := by
  rw [box_card]
  have he : ((2*n+1)^3:ℕ) ≤ (3*(1+N))^3 := Nat.pow_le_pow_left (by omega) 3
  have h' : (((2*n+1)^3:ℕ):ℝ) ≤ ((3*(1+N))^3:ℕ) := by exact_mod_cast he
  exact h'.trans_eq (by push_cast; ring)

theorem combined_size (n m : ℕ) : (box (combine n m)).card = (box n).card * (box m).card := by
  simpa only [Fintype.card_prod,Fintype.card_coe] using (Fintype.card_congr (grid n m)).symm

theorem cap_size (hL : 0 < L) (h : n ≤ N+1) (κ : ℝ) (m : ℕ) :
    wordCap κ m n L ≤
      L * (2 + 27*(box m).card*|log κ| + 27) * (1+(N:ℝ))^3 := by
  have h₁ : 1 ≤ (1+(N:ℝ))^3 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [wordCap,loss,combined_size,Nat.cast_mul,mul_assoc L]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  refine (add_le_add (add_le_add (le_mul_of_one_le_right zero_le_two h₁)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (box_size h)
      (Nat.cast_nonneg _)) (abs_nonneg _))) (box_size h)).trans_eq ?_
  ring

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {r : Route A (Word A m)} {G : Book (Word A m) U}

theorem Track.size (t : Track A r J b G) (κ : ℝ) (hκ : 0 < κ) :
    ∃ M > (0:ℝ), ∀ {p : Letters A}, Lower p κ → ∀ hp : ∀ V x, 0 < entries p V x,
      ∀ N : ℕ, ∀ n ≤ N+1, ∀ x W S,
        |G (box n) (blockTable p hp m n) x W S| ≤ M * (1+(N:ℝ))^3 := by
  obtain ⟨L,hL,hb⟩ := t.block_bound
  refine ⟨L*(2 + 27*(box m).card*|log κ| + 27),by positivity,?_⟩
  intro p h hp N n hn x W S
  exact (hb hκ h hp n x W S).trans (cap_size hL hn κ m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
