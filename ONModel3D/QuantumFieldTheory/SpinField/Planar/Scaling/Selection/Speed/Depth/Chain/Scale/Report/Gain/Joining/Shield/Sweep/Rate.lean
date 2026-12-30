module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Nomination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Replacement
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed weight per leaf pays both the initial
comparison charge and the possible lists of single-sample hits.
The number of eligible tasks is counted only at this last step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

open Real (exp)
open Frontier (total)

variable {C : Finset (Witness T)} {K : ℕ} {ok : Finset T → Prop} {D ρ q : ℝ}

structure Rate (K : ℕ) (θ D ρ q : ℝ) : Prop where
  threshold : 0 ≤ θ
  width : 0 ≤ D
  gain : 0 ≤ q
  first : 2*θ*exp 2 ≤ ρ
  second : exp (2-(K:ℝ)*(θ/16)) ≤ ρ
  lists : D*exp 1*q ≤ ρ

theorem Rate.positive (h : Rate K θ D ρ q) : 0 < ρ :=
  (Real.exp_pos _).trans_le h.second

theorem Rate.start (h : Rate K θ D ρ q) (C : Finset (Witness T)) :
    charge C K θ (Sweep.start T) ≤ cost C ρ :=
  sum_le_sum fun w _ => w.capital K h.threshold h.first h.second

theorem choose_le {a b : ℕ} (hd : 0 ≤ D) (ha : (a:ℝ) ≤ D*b) :
    (a.choose b : ℝ) ≤ (D*exp 1)^b := by
  calc
    _ ≤ (a:ℝ)^b / (b.factorial:ℝ) := Nat.choose_le_pow_div b a
    _ ≤ (D*b)^b / (b.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ha b) (Nat.cast_nonneg _)
    _ = D^b * ((b:ℝ)^b / (b.factorial:ℝ)) := by rw [mul_pow,mul_div_assoc]
    _ ≤ D^b * exp b := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) b) (pow_nonneg hd b)
    _ = _ := by rw [mul_pow,← Real.exp_natCast_mul,mul_one]

theorem Rate.options (h : Rate K θ D ρ q) {w : Witness T} (ok : Finset T → Prop)
    (hd : (w.high.card:ℝ) ≤ D*w.tips) :
    total (w.options ok) q ≤ ρ^w.tips := by
  have hc : ((w.options ok).card:ℝ) ≤ (D*exp 1)^w.tips := by
    refine le_trans ?_ (choose_le h.width hd)
    rw [← card_powersetCard]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  calc
    _ = ∑ _S ∈ w.options ok, q^w.tips := by
      refine sum_congr rfl fun S hS => ?_
      rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2]
    _ ≤ (D*exp 1)^w.tips * q^w.tips := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg h.gain _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg h.width (Real.exp_pos _).le)
        h.gain) h.lists _

def Limited (C : Finset (Witness T)) (D : ℝ) := ∀ w ∈ C, (w.high.card:ℝ) ≤ D*w.tips

theorem Rate.total (h : Rate K θ D ρ q) (hd : Limited C D) (ok : Finset T → Prop) :
    total (choices C ok) q ≤ cost C ρ :=
  (list_cost (p := fun S : Finset T => q^S.card) (fun _ => pow_nonneg h.gain _)
    C (fun w => w.options ok)).trans (sum_le_sum fun w hw => h.options ok (hd w hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
