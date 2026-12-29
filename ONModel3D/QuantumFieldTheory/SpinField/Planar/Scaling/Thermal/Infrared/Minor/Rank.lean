module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Depth

/-! The two-column test follows from the original quantitative minor.
The genuine first moments pay for the shrinking multiplier before the
reference depth is sent to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical.Interaction Filter
open scoped Topology

open Mode (power power_pos entry radius)

variable {P Q : FieldLaw 2} {L : ℕ → Row} {G : ℝ → ℝ} {E : FieldLaw 2 → ℝ}
  {H A : Dipole} {e p q γ D : ℝ}

theorem Resolution.weaken (h : Resolution L P G H A Q e p) (hq : q ≤ p) :
    Resolution L P G H A Q e q := by
  intro r s z hs hf hm
  refine h r s z hs hf ⟨hm.inner,hm.support,hm.positive,fun l b hb => hm.walls l b ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hq).trans_lt hb

theorem of_rank (h : Mode.Rank L P G E H A γ) (hγ : 0 < γ)
    (hm : Initial L G H D) (hQ : Q ∈ cluster P G) :
    Resolution L P G H A Q (E Q) (E Q + γ) := by
  intro r S z hS hf hx j δ hδ
  obtain ⟨B,hB,hb⟩ := h Q hQ r S hS hf hx.inner hx.support j
  have ht := ((tendsto_rpow_neg_atTop hγ).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).const_mul
      (2*B*power (E Q+γ) j)
  rw [mul_zero] at ht
  filter_upwards [hb,ht.eventually_le_const hδ] with k hk hprice
  filter_upwards [hk,hx.walls (j+k) _ (lt_two_mul_self (power_pos (E Q+γ) (j+k))),
    Magnify.small_radius hS hx.inner hx.support (j+k)] with i hi hi' hu
  have hz := hx.positive i
  rw [← hm.limsup_cost hu.1 hu.2 hz.le] at hi'
  filter_upwards [hi,eventually_lt_of_limsup_lt hi' (hm.bounded hu.1 hu.2 hz.le)] with n hn hn'
  have hcost : z i * (B * power (-(E Q+2*γ)) k *
      (L n).cost G H (r i) (radius (j+k) (S i))) ≤ δ := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hn'.le (mul_pos hB (power_pos ..)).le).trans
      ((Mode.price j k B (E Q) γ).trans_le hprice)
  intro Y hY
  have htest := hn Y (Or.imp_right Or.inl hY)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left htest hz.le).trans hcost)
  rw [← abs_of_pos hz, ← abs_mul, mul_sub, mul_left_comm (z i) (power _ _ * _),
    mul_left_comm (z i) (power _ _ * _), abs_of_pos hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
end
