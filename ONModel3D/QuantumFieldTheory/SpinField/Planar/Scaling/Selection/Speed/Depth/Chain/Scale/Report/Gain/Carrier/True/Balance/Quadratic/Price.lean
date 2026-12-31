module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Parcel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Receive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a common size bound, screening, posterior response and the
change of the observed law all cost the square of the log distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Real (exp)

variable {P : Precision} {B a d D : ℝ} {n k s : ℕ}

theorem Precision.charge_bound (hB : 0 ≤ B) (hb : B ≤ P.H) (ha : a^2 ≤ P.err 2) :
    charge B a ≤ P.err 5 := by
  have hw : 48 + 144*B^2 ≤ P.H^3 := by
    have h₁ := P.pow_one_le 2
    have h₂ := pow_le_pow_left₀ hB hb 2
    refine le_trans ?_ (P.increase (by norm_num : (192:ℝ) ≤ 256) 2)
    linarith only [h₁,h₂]
  rw [charge,← P.err_mul 3 2]
  exact mul_le_mul hw ha (sq_nonneg _) (P.pow_pos _).le

theorem Precision.screen_bound (hn : (n:ℝ) ≤ P.H) (hD : 0 ≤ D) (hu : D ≤ P.H)
    (he : exp (-(d/k*s)) ≤ P.E) (ha : a^2 ≤ P.err 2) :
    screenCost n k s P.H D d a ≤ P.err 6 := by
  have h₁ : 1+4*P.H ≤ P.H^2 := by
    refine le_trans ?_ (P.increase (by norm_num : (5:ℝ) ≤ 256) 1)
    rw [pow_one]
    linarith only [P.one]
  have h₂ : 1+(n:ℝ)*D ≤ P.H^3 := by
    have hh := mul_le_mul hn hu hD P.pos.le
    rw [← sq] at hh
    exact P.plus (i := 0) (by rw [pow_zero]) hh
  have h₃ : (1+4*P.H)*((1+(n:ℝ)*D)*exp (-(d/k*s))) ≤ P.err 5 := by
    rw [← mul_assoc,Precision.err,show (5:ℕ) = 2+3 from rfl,pow_add]
    exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (P.pow_pos _).le)
      he (Real.exp_pos _).le (mul_nonneg (P.pow_pos _).le (P.pow_pos _).le)
  have h₄ : 4*P.H*(2*a)^2 ≤ P.err 4 := by
    rw [show 4*P.H*(2*a)^2 = 16*(P.H*a^2) by ring]
    refine le_trans ?_ (P.err_increase (by norm_num : (16:ℝ) ≤ 256) 3)
    rw [← P.err_next 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha P.pos.le) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num : (0:ℝ) ≤ 3)).trans
    (P.err_pair (by norm_num) (by norm_num) 5 4)

theorem Precision.response_bound (hn : (n:ℝ) ≤ P.H) (hB : 0 ≤ B) (hb : B ≤ P.H)
    (ha : a^2 ≤ P.err 2) :
    8*(P.H^16+n)*charge B a ≤ P.err 23 := by
  have h₁ : P.H^16+(n:ℝ) ≤ P.H^17 :=
    P.plus le_rfl (j := 1) (by rwa [pow_one])
  have h₂ : 8*(P.H^16+(n:ℝ)) ≤ P.H^18 :=
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8)).trans
      (P.increase (by norm_num) _)
  rw [← P.err_mul 18 5]
  exact mul_le_mul h₂ (Precision.charge_bound hB hb ha) (charge_nonneg _ _) (P.pow_pos _).le

theorem Precision.observed_bound (hB : 0 ≤ B) (hb : B ≤ P.H)
    (ha : a^2 ≤ P.err 2) :
    (2*(2*(2*a+charge B a)))^2 ≤ P.err 16 := by
  have hc := Precision.charge_bound hB hb ha
  have hc' : charge B a ^ 2 ≤ P.err 10 := by
    rw [sq,← P.err_mul 5 5]
    exact mul_le_mul (hc.trans (P.err_le 5)) hc (charge_nonneg _ _) (P.pow_pos _).le
  have he := ha.trans (P.err_mono (by decide : 2 ≤ 10))
  refine le_trans ?_ ((P.err_increase (by norm_num : (160:ℝ) ≤ 256) 10).trans
    (P.err_mono (by decide : 11 ≤ 16)))
  nlinarith only [hc',he,sq_nonneg (2*a-charge B a)]

variable {X : Type} [Fintype X] {p q : Law X}

theorem Close.parcel (h : Close p q k B a) (ha : a^2 ≤ P.err 2) :
    Parcel P p q k 16 := by
  refine ⟨2,a,h.right,?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
    ((P.err_increase (by norm_num) 2).trans (P.err_mono (by decide)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
