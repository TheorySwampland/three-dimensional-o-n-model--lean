module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Approximate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use a single exponential parameter to pay for the common finite
window, the tails, and the cost of the unit translation primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

/-- The small parameter is exp (-4096 x). A polynomial in the
logarithmic radius can be paid for with one factor exp x. -/
def exponential (hx : 256 ≤ x) : Precision where
  H := exp x
  E := exp (-(8192*x))
  reserve := 8192
  large := le_trans (by linarith only [hx]) (Real.add_one_le_exp x)
  positive := Real.exp_pos _
  small := Real.exp_le_one_iff.mpr (by linarith only [hx])
  tail := by
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    exact Real.one_le_exp (by norm_num)

theorem exponential_error (hx : 256 ≤ x) :
    (exponential hx).err 89 ≤ exp (-(4096*x))^((63:ℝ)/32) := by
  change exp x ^ 89 * exp (-(8192*x)) ≤ _
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hx]

theorem exponential_cost (hx : 256 ≤ x) :
    (exponential hx).H^43 ≤ exp (-(4096*x))^(-(1:ℝ)) := by
  change exp x ^ 43 ≤ _
  rw [← Real.exp_natCast_mul,← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [hx]

theorem exponential_square (hx : 256 ≤ x) :
    exp (-(4096*x))^2 = (exponential hx).E := by
  rw [← Real.exp_natCast_mul]
  change exp _ = exp (-(8192*x))
  congr 1
  push_cast
  ring

theorem exponential_decay (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hr : 8192*I ≤ d*R) :
    exp (-(d*s)) ≤ (exponential hx).E^I := by
  change exp _ ≤ exp (-(8192*x))^I
  rw [← Real.exp_natCast_mul]
  have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ x by linarith only [hx])
  exact Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_left hs hd.le])

theorem exponential_small (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hr : 8192 ≤ d*R) :
    exp (-(d*s)) ≤ (exponential hx).E := by
  simpa only [pow_one] using exponential_decay hx hs hd (by simpa using hr : 8192*((1:ℕ):ℝ) ≤ d*R)

theorem exponential_width (hx : 256 ≤ x) (hs : (s:ℝ) ≤ R*x+1)
    (he : 0 < e) (hr : e*(128*(R+1)) ≤ 1) :
    exp (e*(128*s:ℕ)) ≤ (exponential hx).H := by
  apply Real.exp_le_exp.mpr
  have hx' : 0 ≤ x := by linarith only [hx]
  have hu : ((128*s:ℕ):ℝ) ≤ 128*(R+1)*x := by
    push_cast
    linarith only [hx,hs]
  exact (mul_le_mul_of_nonneg_left hu he.le).trans
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left hx' hr)

theorem Precision.primitive (P : Precision) (he : 0 < e) (hD : D ≤ P.H)
    (hN : Within P N) (hs : s ≤ N) (hw : exp (e*N) ≤ P.H)
    (hi : 2*(1-exp (-e))⁻¹ ≤ P.H) :
    2*exp (e*s)*P.H^3 + pathCost e N (P.H^33) + 2*D ≤ P.H^41 := by
  have h₁ : 0 < 1-exp (-e) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [he]))
  have hu := P.pos
  have h₂ : 2 ≤ P.H := le_trans (by norm_num) P.large
  have hn : (N:ℝ) ≤ P.H := (Nat.cast_le.mpr (Nat.le_succ N)).trans hN.length
  have h₃ : pathCost e N (P.H^33) ≤ P.H^39 := by
    refine le_trans (b := P.H*(P.H*(P.H*P.H*(P.H*P.H*P.H^33)))) ?_ (le_of_eq (by ring))
    exact mul_le_mul hN.volume (mul_le_mul hn
      (mul_le_mul (mul_le_mul hi hw (Real.exp_pos _).le hu.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul h₂ hw (Real.exp_pos _).le hu.le)
          (P.pow_pos _).le) (by positivity) (by positivity)) (by positivity) hu.le)
      (by positivity) hu.le
  have h₄ : 2*exp (e*s)*P.H^3 ≤ P.H^5 := by
    have hv := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) he.le)).trans hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h₂ hv (Real.exp_pos _).le hu.le)
      (P.pow_pos 3).le).trans_eq (by ring)
  have h₅ : 2*D ≤ P.H^2 := by
    exact (mul_le_mul_of_nonneg_left hD zero_le_two).trans (by simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1)
  exact P.plus (P.plus h₄ h₃) h₅

theorem Precision.shift_budget (P : Precision) (hT : T ≤ P.H)
    (hU : flowCost e 1 ≤ P.H) (hV : exp e*(1-exp (-(e/2)))⁻¹ ≤ P.H) :
    T + flowCost e (P.H^41) ≤ P.H^43 ∧ P.H^41*exp e*(1-exp (-(e/2)))⁻¹ ≤ P.H^43 := by
  have h : flowCost e (P.H^41) ≤ P.H^42 := by
    rw [show flowCost e (P.H^41) = flowCost e 1 * P.H^41 by unfold flowCost; ring,pow_succ' P.H 41]
    exact mul_le_mul_of_nonneg_right hU (P.pow_pos _).le
  refine ⟨P.plus (i := 1) (by rwa [pow_one]) h,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hV (P.pow_pos _).le).trans
    (by rw [← pow_succ]; exact P.pow_mono (by decide))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
