module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Total
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first moment at the calibrated radius controls every prescribed higher moment at radius one, including one more unit of error for a terminal correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {k : ℕ}

theorem moment (p : Cost.Rate k) (r : ℕ) (h : 8*((r:ℝ)+1)*p.low ≤ p.decay) :
    ∀ᶠ j : ℕ in atTop, ∀ {Ω I : Type} [Fintype Ω] [Fintype I]
      (Q : Model Ω) (T : Kernel Ω I) (f g : I → Direction),
      (∀ o, testNorm k (p.s j) (f o) ≤ 6*p.B j) →
      (∀ o, testNorm k (p.s j) (g o) ≤ 6*p.B j) →
      Q.fare T k (p.s j) (f-g) ≤ (fee k (p.B j)+1)*p.E j →
      ∑ i, Q.charge T i * (testNorm k 1 ((f-g) i))^(r+1) ≤ exp (-(p.decay/2)*j) := by
  filter_upwards [decay p r h] with j hj Ω I _ _ Q T f g hf hg he
  have hb : 0 ≤ p.B j := (exp_pos _).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ exp (p.low*j)^(r+1)*(12*p.B j)^r)).trans hj)
  rw [Model.fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : testNorm k (p.s j) ((f-g) i) ≤ 12*p.B j := by
    rw [Pi.sub_apply]
    exact (map_sub_le_add ..).trans ((add_le_add (hf i) (hg i)).trans_eq (by ring))
  have hz := Assembly.expand ((f-g) i) p.low_pos k j
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..) hz (r+1))
    (Q.charge_nonneg T i)).trans ?_
  rw [mul_pow,pow_succ (testNorm _ _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (apply_nonneg ..) hi r)
      (apply_nonneg ..)) (by positivity)) (Q.charge_nonneg T i)).trans_eq ?_
  unfold Cost.Rate.s
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
