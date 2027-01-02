module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Jensen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed moment of the uncut prediction is controlled by the genuine shell law, its joint density with the test and the moment of that test. No atomwise lower price is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

private theorem product_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a*b*c)^12 ≤ a^36 + b^36 + c^36 := by
  let H := max (max a b) c
  have h₁ : a ≤ H := (le_max_left a b).trans (le_max_left ..)
  have h₂ : b ≤ H := (le_max_right a b).trans (le_max_left ..)
  have h₃ : c ≤ H := le_max_right ..
  have hp := hc.trans h₃
  have he : (a*b*c)^12 ≤ H^36 :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul (mul_le_mul h₁ h₂ hb hp) h₃ hc (by positivity)) 12).trans_eq (by ring)
  have h₄ := pow_nonneg ha 36
  have h₅ := pow_nonneg hb 36
  have h₆ := pow_nonneg hc 36
  unfold H at he
  rcases max_choice (max a b) c with h|h
  · rw [h] at he
    rcases max_choice a b with h'|h' <;> rw [h'] at he <;> linarith only [he,h₄,h₅,h₆]
  rw [h] at he
  linarith only [he,h₄,h₅]

theorem predicted_point (k : ℕ) (d u f : Direction) (hd : coeff 0 d = 1) :
    testNorm k 1 (u*d⁻¹*f)^12 ≤
    (k+1:ℝ)^12 * ((1+testNorm k 1 d)^(k*36) +
      (1+testNorm k 1 u)^36 + testNorm k 1 f^36) := by
  have h (x : Direction) := apply_nonneg (testNorm k 1) x
  have hm := Screen.inverse_bound (show constantCoeff d = 1 by
    rw [← coeff_zero_eq_constantCoeff_apply,hd]) k
  have hu : testNorm k 1 (u*d⁻¹) ≤ (1+testNorm k 1 u)*((k+1:ℝ)*(1+testNorm k 1 d)^k) :=
    (map_mul_le_mul ..).trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hm (h _)
      (add_nonneg zero_le_one (h _)))
  have hv := (map_mul_le_mul (testNorm k 1) (u*d⁻¹) f).trans
    (mul_le_mul_of_nonneg_right hu (h _))
  rw [mul_comm (1+testNorm k 1 u),mul_assoc (k+1:ℝ),mul_assoc (k+1:ℝ)] at hv
  refine (pow_le_pow_left₀ (h _) hv 12).trans ?_
  rw [mul_pow,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (product_three (pow_nonneg (add_nonneg zero_le_one (h d)) _)
      (add_nonneg zero_le_one (h u)) (h f)) (by positivity)

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

set_option maxHeartbeats 1200000 in
theorem predicted_moment (ht : ∀ o, 0 < Q.charge T o) (k : ℕ) (f : I → Direction) :
    moment Q T k 12 (forecast Q T (report P f)) ≤
      (k+1:ℝ)^12 * (Q.price T k (k*36) + Q.price (T.join P) k 36 + moment Q P k 36 f) := by
  let v (o : Y) (i : I) := Q.tilt (T.join P) (o,i) * (Q.tilt T o)⁻¹ * f i
  let r (o : Y) (i : I) := testNorm k 1 (v o i)
  have hs (o : Y) :
      testNorm k 1 (forecast Q T (report P f) o) ≤ ∑ i, Q.conditional T P o i * r o i := by
    rw [forecast_report]
    refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
    rw [mul_assoc]
    exact (scaled ..).trans_eq (by rw [abs_of_nonneg (Q.conditional_nonneg ..)])
  have hu (o : Y) :
      Q.charge T o * testNorm k 1 (forecast Q T (report P f) o)^12 ≤
        ∑ i, Q.charge (T.join P) (o,i) * r o i^12 := by
    have hv := Probe.jensen (Q.conditional_nonneg T P o) (Q.conditional_total T P o (ht o)) (r o) 12
    have hn (i : I) : 0 ≤ r o i := apply_nonneg ..
    rw [abs_of_nonneg ((apply_nonneg ..).trans (hs o))] at hv
    simp only [abs_of_nonneg (hn _)] at hv
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (apply_nonneg ..) (hs o) 12).trans hv)
      (ht o).le).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [← mul_assoc,Model.conditional,mul_div_cancel₀ _ (ht o).ne']
  refine (sum_le_sum (s := univ) fun o _ => hu o).trans ?_
  have hd : Q.price T k (k*36) =
      ∑ o, ∑ i, Q.charge (T.join P) (o,i) * (1+testNorm k 1 (Q.tilt T o))^(k*36) := by
    simp only [Model.price,TreeJet.moment,← sum_mul,Q.left]
  have hf : moment Q P k 36 f =
      ∑ o, ∑ i, Q.charge (T.join P) (o,i) * testNorm k 1 (f i)^36 := by
    rw [sum_comm (s := (univ : Finset Y))]
    simp only [moment,← sum_mul,Q.right]
  rw [hd,hf,Model.price,TreeJet.moment,Fintype.sum_prod_type]
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun o _ => sum_le_sum fun i _ => ?_
  rw [← mul_add,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (predicted_point k _ _ _ (Q.density_zero _))
    (Q.charge_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
