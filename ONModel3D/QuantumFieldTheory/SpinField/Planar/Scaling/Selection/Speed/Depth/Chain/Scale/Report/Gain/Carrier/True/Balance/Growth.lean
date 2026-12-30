module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.OrderCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Accumulate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the path length, volume and translation bounds while
retaining one common exponential rate. -/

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

theorem path_rate (hd : 0 < d) (hD : 0 < D) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ n : ℕ,
      pathCost a (n+1) (D*exp (-(d*n))) ≤ B*exp (-(a*n)) ∧
      (box n).card*(D*exp (-(d*n))) ≤ B*exp (-(a*n)) := by
  let a := d/4
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < 1-exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ha]))
  let E := 4*(1-exp (-a))⁻¹*exp (a+a)*D
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨M,hM,hp⟩ := power_decay 4 (show 0 < 2*a by positivity)
  refine ⟨a,ha,27*(E+D)*M,by positivity,fun n => ?_⟩
  let t := 1+(n:ℝ)
  let u := exp (-(2*a*n))
  have ht : 1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hu : 0 < u := Real.exp_pos _
  have h₁ : 27*(E+D)*(t^4*u) ≤ 27*(E+D)*M*exp (-(a*n)) := by
    have h := hp n (Nat.cast_nonneg _)
    rw [show 2*a/2 = a by ring] at h
    rw [mul_assoc _ M]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  constructor
  · have hj : exp (a*((n+1:ℕ):ℝ)) * exp (a*((n+1:ℕ):ℝ)) * exp (-(d*n)) = exp (a+a)*u := by
      unfold u
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      push_cast
      unfold a
      ring
    calc
      _ = (box (n+1)).card*t*(E*u) := by
        unfold pathCost E
        rw [show 4*(1-exp (-a))⁻¹*exp (a+a)*D*u =
          4*(1-exp (-a))⁻¹*D*(exp (a+a)*u) by ring,← hj]
        unfold t
        push_cast
        ring
      _ ≤ 27*t^3*t*(E*u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (box_size le_rfl) ht'.le) (by positivity)
      _ = 27*E*(t^4*u) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD.le) (by norm_num : (0:ℝ) ≤ 27))
        (by positivity)).trans h₁
  · have h₂ : exp (-(d*n)) ≤ u := Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (by unfold a; linarith only [hd]) (Nat.cast_nonneg _)))
    calc
      _ ≤ 27*t^3*(D*u) := mul_le_mul (box_size (Nat.le_succ n))
        (mul_le_mul_of_nonneg_left h₂ hD.le) (by positivity) (by positivity)
      _ ≤ 27*t^4*((E+D)*u) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 3 ≤ 4)) (by norm_num))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE.le) hu.le) (by positivity) (by positivity)
      _ = 27*(E+D)*(t^4*u) := by ring
      _ ≤ _ := h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
