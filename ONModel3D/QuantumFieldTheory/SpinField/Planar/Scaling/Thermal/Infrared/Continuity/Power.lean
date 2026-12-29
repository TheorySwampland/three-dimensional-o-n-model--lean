module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Limit

/-! A positive leading term at a single endpoint tests every larger
exponent. Neither this coefficient nor the error rate is uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power power_pos)

variable {Q : FieldLaw 2} {H A : Dipole} {Δ e α a D p b : ℝ}

def reading (Q : FieldLaw 2) (H A : Dipole) (Δ : ℝ) (k : ℕ) :=
  covariance Q (fun t => t^(-2*Δ)) H A 1 (2^k)

theorem growth (h : Radial Q H A Δ e α a 1 D) (hα : 0 < α) (ha : 0 < a)
    (hp : e < p) :
    Tendsto (fun k => power p k * reading Q H A Δ k) atTop atTop := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))
  refine (ht.atTop_mul_pos ha (Mode.leading h hα)).congr fun k => ?_
  dsimp only [Function.comp_apply, power, reading]
  rw [← mul_assoc, ← Real.rpow_add (by positivity), sub_add_cancel]

theorem strict_step (h : Radial Q H A Δ e α a 1 D) (hα : 0 < α) (ha : 0 < a)
    (hb : e < b) :
    ∀ᶠ k in atTop, (2:ℝ)^(-b) * reading Q H A Δ k < reading Q H A Δ (k+1) := by
  have ht := Mode.leading h hα
  have hu := (ht.const_mul ((2:ℝ)^(-b))).eventually_lt
    ((ht.comp (tendsto_add_atTop_nat 1)).const_mul ((2:ℝ)^(-e)))
    (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hb)) ha)
  filter_upwards [hu] with k hk
  refine lt_of_mul_lt_mul_left ?_ (power_pos e k).le
  rw [mul_left_comm]
  refine hk.trans_eq ?_
  dsimp only [Function.comp_apply, power, reading]
  rw [pow_succ', Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
