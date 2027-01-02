module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the true density moments for the joint gate and its marginal to price a terminal prediction at any prescribed positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Finset PowerSeries TreeJet WordJet
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Condition (forecast)
open scoped Classical

variable {Ω I Y : Type} [Fintype Ω] [Fintype I] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {k n : ℕ} {B : ℝ} {F : Ω → Direction}

theorem conditional (P : Kernel Ω I) (f : I → Direction) (ht : ∀ o, 0 < Q.charge T o)
    (k n : ℕ) :
    Condition.moment Q T k n (forecast Q T (report P f)) ≤
      ∑ z, Q.charge (T.join P) z * testNorm k 1
        (Q.tilt (T.join P) z * (Q.tilt T z.1)⁻¹ * f z.2)^n := by
  let v (o : Y) (i : I) := Q.tilt (T.join P) (o,i) * (Q.tilt T o)⁻¹ * f i
  let r (o : Y) (i : I) := testNorm k 1 (v o i)
  have hs (o : Y) :
      testNorm k 1 (forecast Q T (report P f) o) ≤ ∑ i, Q.conditional T P o i * r o i := by
    rw [Condition.forecast_report]
    refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
    rw [mul_assoc]
    exact (scaled ..).trans_eq (by rw [abs_of_nonneg (Q.conditional_nonneg ..)])
  rw [Condition.moment,Fintype.sum_prod_type]
  refine sum_le_sum fun o _ => ?_
  have hv := Probe.jensen (Q.conditional_nonneg T P o) (Q.conditional_total T P o (ht o)) (r o) n
  have hn (i : I) : 0 ≤ r o i := apply_nonneg ..
  rw [abs_of_nonneg ((apply_nonneg ..).trans (hs o))] at hv
  simp only [abs_of_nonneg (hn _)] at hv
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (apply_nonneg ..) (hs o) n).trans hv)
    (ht o).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc,Model.conditional,mul_div_cancel₀ _ (ht o).ne']

set_option maxHeartbeats 1800000 in
theorem estimated (ht : ∀ o, 0 < Q.charge T o) (hn : 1 ≤ n)
    (hk : (k+1:ℝ) ≤ B) (hf : ∀ x, testNorm k 1 (F x) ≤ B)
    (hh : Q.price T k (k*(2*n)) ≤ B)
    (hj : Q.price (T.join (Kernel.reveal id)) k (2*n) ≤ B) :
    BoundedJet (baseline Q) k n (B^4) (report T (forecast Q T F)) := by
  let P : Kernel Ω Ω := Kernel.reveal id
  have hB := (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k)).trans hk
  have hb := zero_le_one.trans hB
  have he := conditional P F ht k n
  rw [show report P F = F by rw [show P = Kernel.reveal id from rfl,
    Kernel.report_reveal,Function.comp_id]] at he
  refine Condition.reported _ _ (by positivity) (he.trans ?_)
  rw [show B^4 = B^2*(B*B) by ring]
  refine Middle.paired (f := fun z => 1+testNorm k 1 (Q.tilt (T.join P) z))
    (g := fun z => (1+testNorm k 1 (Q.tilt T z.1))^k)
    (Q.charge_nonneg _) hb hb (by positivity) ?_ ?_ ?_
  · intro z
    have hd := Screen.inverse_bound (show constantCoeff (Q.tilt T z.1) = 1 by
      rw [← coeff_zero_eq_constantCoeff_apply,Model.tilt,Q.density_zero]) k
    have hu := apply_nonneg (testNorm k 1) (Q.tilt T z.1)
    have hv := apply_nonneg (testNorm k 1) (Q.tilt (T.join P) z)
    refine (map_mul_le_mul ..).trans ((mul_le_mul ((map_mul_le_mul ..).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (hd.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
        (apply_nonneg ..) (by positivity))) (hf z.2) (apply_nonneg ..) (by positivity)).trans_eq ?_)
    ring
  · exact hj.trans (le_self_pow₀ hB (by omega))
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,Q.left,← pow_mul]
  exact hh.trans (le_self_pow₀ hB (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
