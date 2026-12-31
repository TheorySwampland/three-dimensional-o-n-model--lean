module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Slot
import Mathlib.Tactic.Positivity

/-! A finite signed sum of diagonal tests controls one marked slot.
Both moment bounds and comparison with another panel pass through it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X]

def polarSum (n : ℕ) (F : ℕ → X → ℝ) :=
  ((-1:ℝ)^n / ((n+1).factorial:ℝ)) •
    ∑ S ∈ (range n).powerset, ((-1:ℤ)^S.card) • F S.card

theorem singleSlot_eq (p : Law X) (u : X → I) (n : ℕ) (D W G : X → ℝ) :
    singleSlot p u n D W G = polarSum n (fun i =>
      Fibre.response p u (n+1) ((i:ℝ) • D + W) G - Fibre.response p u (n+1) ((i:ℝ) • D) G) :=
  rfl

section
omit [Fintype X]

theorem polarSum_apply (n : ℕ) (F : ℕ → X → ℝ) (x : X) :
    polarSum n F x = ((-1:ℝ)^n / ((n+1).factorial:ℝ)) *
      ∑ S ∈ (range n).powerset, (-1:ℝ)^S.card * F S.card x := by
  simp only [polarSum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem polarSum_sub {Y : Type} (n : ℕ) (F : ℕ → X → ℝ) (G : ℕ → Y → ℝ) (u : X → Y) :
    (fun x => polarSum n F x - polarSum n G (u x)) =
      polarSum n (fun i x => F i x - G i (u x)) := by
  funext x
  simp only [polarSum_apply,mul_sub,sum_sub_distrib]

theorem polarSum_bound {n : ℕ} {F : ℕ → X → ℝ} (x : X) :
    |polarSum n F x| ≤ ∑ S ∈ (range n).powerset, |F S.card x| := by
  have hp : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
  rw [polarSum_apply,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (zero_lt_one.trans_le hp)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (one_div_le_one_div_of_le zero_lt_one hp
    |>.trans_eq (div_one _))).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_refl]

end

theorem Moment.polar {p : Law X} {P : Precision} {k n i : ℕ} {F : ℕ → X → ℝ}
    (hk : 0 < k) (hc : (2:ℝ)^n ≤ P.H)
    (h : ∀ j ≤ n, Moment p k (P.err i) (F j)) :
    Moment p k (P.err (i+1)) (polarSum n F) := by
  have hs : (((range n).powerset.card:ℕ):ℝ) ≤ P.H := by
    rw [card_powerset,card_range,Nat.cast_pow,Nat.cast_ofNat]
    exact hc
  refine (Moment.total _ hk hs (F := fun S x => |F S.card x|) ?_).dom fun x =>
    (polarSum_bound x).trans (le_abs_self _)
  intro S hS
  have hi : S.card ≤ n := (card_le_card (mem_powerset.mp hS)).trans_eq (card_range _)
  exact (h S.card hi).dom fun x => le_of_eq (abs_abs _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
