module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second-order bound for the oscillatory factor of an affine
Lorentz boost. The slope need not be small on the energy cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open Complex

def wave (r : ℝ) : ℂ := exp (I * (r:ℂ))

theorem unit (r : ℝ) : ‖wave r‖ = 1 := by
  rw [wave,mul_comm,norm_exp_ofReal_mul_I]

theorem wave_add (r s : ℝ) : wave (r+s) = wave r * wave s := by
  rw [wave,wave,wave,ofReal_add,mul_add,exp_add]

private theorem variation (r s : ℝ) : ‖wave (r+s) - wave r‖ ≤ |s| := by
  rw [wave_add,← mul_sub_one,norm_mul,unit,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

private theorem quadratic (r : ℝ) : ‖wave r - 1 - I * r‖ ≤ 2*r^2 := by
  by_cases hr : |r| ≤ 1
  · have h := norm_exp_sub_one_sub_id_le (x := I * r)
      (by rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]; exact hr)
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,sq_abs] at h
    exact h.trans (by linarith only [sq_nonneg r])
  have hu : ‖wave r - 1‖ ≤ ‖r‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (norm_sub_le ..).trans ((add_le_add_left hu _).trans ?_)
  rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,← sq_abs r]
  nlinarith only [not_le.mp hr]

private theorem hyperbolic {s : ℝ} (hs : |s| ≤ 1) :
    |Real.sinh s - s| ≤ s^2 ∧ |Real.cosh s - 1| ≤ s^2 := by
  have hu := Real.abs_exp_sub_one_sub_id_le hs
  have hv := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rwa [abs_neg])
  rw [neg_sq] at hv
  rw [Real.sinh_eq,Real.cosh_eq]
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  obtain ⟨hc,hd⟩ := abs_le.mp hv
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ha,hb,hc,hd]

theorem remainder {s : ℝ} (hs : |s| ≤ 1) (r a b : ℝ) :
    ‖wave (r + Real.sinh s * a + (Real.cosh s-1) * b) - wave r -
      (s:ℂ) * (wave r * (I * a))‖ ≤ (2*a^2 + |a| + |b|)*s^2 := by
  obtain ⟨h₁,h₂⟩ := hyperbolic hs
  let u := (Real.sinh s - s)*a + (Real.cosh s-1)*b
  have hu : |u| ≤ s^2*|a| + s^2*|b| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  have he : r + Real.sinh s * a + (Real.cosh s-1) * b = r + s*a + u := by
    unfold u
    ring
  rw [he,show wave (r + s*a + u) - wave r - (s:ℂ) * (wave r * (I * a)) =
    (wave (r + s*a + u) - wave (r + s*a)) +
      wave r * (wave (s*a) - 1 - I * ((s*a:ℝ):ℂ)) by
        rw [wave_add r (s*a),ofReal_mul]
        ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,unit,one_mul]
  exact (add_le_add ((variation _ _).trans hu) (quadratic _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
end
