module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Control the change of a real posterior by clipping at half the exponential gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}

theorem trim {X : Type} [Fintype X] {p : Law X} {F : X → ℝ} (h : Moment p (2*k) M F)
    (t : ℝ) : Moment p k (M^2*exp (-t)) (fun x => F x - Spin.cut (exp t) (F x)) := by
  rw [mul_comm]
  refine (h.sq.mul (g := fun _ => exp (-t)) (Real.exp_pos _).le
    (fun _ => (abs_of_pos (Real.exp_pos _)).le)).dom fun x => ?_
  refine (Spin.cut_error (Real.exp_pos t) (F x) 1).trans_eq ?_
  rw [pow_one,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),Real.exp_neg,div_eq_mul_inv,mul_comm]

def charge (C : ℝ) := 6+8*(1+C)

theorem charge_pos (h : 0 ≤ C) : 0 < charge C := by unfold charge; positivity

theorem price {p : Law (Word A N)} {h : box n ⊆ box N} {F : Word A N → ℝ}
    {I : Type} {u : Word A N → I}
    (hs : Barrier p (mask D) m h (C*exp (-(c*n))))
    (hk : 0 < k) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hf : Moment p (2*k) M F) (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (ht : Sees (chart (mask D)) u) (hi : Sees u (localChart (mask D) h)) :
    Moment p k (charge C * M^2 * exp (-(c/k/2*n)))
      (fun x => expect p (chart (mask D)) F x - expect p u F x) := by
  let t := c/k/2*n
  have hh := hs.localize hk (by positivity : 0 ≤ (1+C)*exp (-(c/k*n)))
    (root_decay hk hC c n) (Real.exp_pos t) (fun x => Spin.cut_bound (Real.exp_pos t).le (F x))
    (fun x y e => congrArg (Spin.cut (exp t)) (hF x y e)) ht hi
  have ha := (trim hf t).post hk (chart (mask D))
  have hb := (trim hf t).post hk u
  refine ((ha.add (hh.sub hb hk) hk).mono ?_).dom fun x => le_of_eq (congrArg abs ?_)
  · have he : exp t * exp (-(c/k*n)) = exp (-t) := by
      rw [← Real.exp_add]
      exact congrArg exp (by unfold t; ring)
    have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ hM (n := 2))
      (by positivity : 0 ≤ (1+C)*exp (-t))
    change _ ≤ charge C * M^2 * exp (-t)
    rw [show 2*exp t*((1+C)*exp (-(c/k*n))) = 2*((1+C)*exp (-t)) by rw [← he]; ring]
    unfold charge
    nlinarith only [hl]
  simp only [expect_sub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
