module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve enough of the area decay to restore the full observation radius and pay the supremum factors for every fixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Filter Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {k r j : ℕ}

def amount (k : ℕ) := 2*((k:ℝ)+1)*(2*506+16)+1

theorem fee_le {b : ℝ} (hb : 1 ≤ b) (k : ℕ) : fee k b + 1 ≤ amount k * b^5 := by
  have hh : (1:ℝ) ≤ b^5 := one_le_pow₀ hb
  rw [fee,amount,add_mul,one_mul,mul_assoc (2*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)) hh

theorem decay (p : Cost.Rate k) (r : ℕ) (h : 8*((r:ℝ)+1)*p.low ≤ p.decay) :
    ∀ᶠ j : ℕ in atTop,
      exp (p.low*j)^(r+1) * (12*p.B j)^r * ((fee k (p.B j)+1)*p.E j) ≤
        exp (-(p.decay/2)*j) := by
  let e := p.decay - (((r:ℝ)+1)*p.low+3*((r:ℝ)+5)*p.high)
  have he : p.decay/2 < e := by
    have hh := mul_le_mul_of_nonneg_left p.high_le (Nat.cast_nonneg (α := ℝ) r)
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) p.positive.le
    unfold e
    linarith only [h,p.high_le,p.positive,hh,ht]
  filter_upwards [Adjust.save he (12^r*amount k)] with j hj
  have hb : 1 ≤ p.B j := one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg (by norm_num) p.positive.le) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fee_le hb k)
    (show 0 ≤ p.E j from (exp_pos _).le)) (by positivity)).trans ?_
  calc
    _ = (12^r*amount k) * (exp (p.low*j)^(r+1) * (p.B j)^(r+5) * p.E j) := by
      rw [mul_pow,pow_add _ r 5]
      ring
    _ = (12^r*amount k) * exp (-e*j) := by
      rw [Cost.Rate.B,Cost.Rate.E,← exp_natCast_mul,← exp_natCast_mul,
        ← exp_add,← exp_add]
      unfold e
      congr 2
      push_cast
      ring
    _ ≤ _ := hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
