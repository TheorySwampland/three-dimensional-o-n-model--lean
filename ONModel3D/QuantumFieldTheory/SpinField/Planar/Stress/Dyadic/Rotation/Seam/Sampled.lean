module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Branch

/-! # Bounds for interpolation and rounding at the lattice scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Filter Real

/-- Raw estimates before absorbing the cost of deleting the high-energy part. -/
structure Sampled (N R : ℝ) {ι : Type} [Fintype ι] (X : ι → ℝ)
    (Y : (ι → ℤ) → ℂ) (g : (ι → ℂ) → ℂ) (C : ℝ) (n : ℕ) (μ : ℝ) : Prop where
  mu_pos : 0 ≤ μ
  order : (n:ℝ) ≤ 2*N
  mu_le : μ ≤ R^2
  holo : Differentiable ℂ g
  bound : ∀ z, (∀ i, ‖z i - (X i:ℂ)‖ ≤ R^(-(1/5:ℝ))) → ‖g z‖ ≤ exp (C*N^17)
  grid : ∀ p : ι → ℤ, (∀ i, |(p i:ℝ) / R - X i| ≤ R^(-(1/5:ℝ))) →
    ‖g (fun i => (p i:ℂ)/R) - Y p‖ ≤
      (n:ℝ)*μ^n*exp (-(R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ))))

structure SampleReady (C N R : ℝ) : Prop where
  large : 2000 ≤ N
  cost : C ≤ N
  lower : exp (N^200) ≤ R

theorem sample_ready (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R → SampleReady C N R := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop C] with N hn hc
  exact fun _ hr => ⟨hn,hc,hr⟩

namespace SampleReady

variable {C N R : ℝ} (h : SampleReady C N R)
include h

theorem npos : 1 ≤ N := by linarith only [h.large]
theorem rpos : 0 < R := (exp_pos _).trans_le h.lower
theorem one_le : 1 ≤ R := (one_le_exp_iff.mpr (by positivity)).trans h.lower

theorem log_lower : 2000 * N^18 ≤ log R := by
  have hp : 0 ≤ N := zero_le_one.trans h.npos
  exact (Harmonic.decay_order h.large (by decide : 18 < 200)).trans
    ((le_log_iff_exp_le h.rpos).mpr h.lower)

theorem budget : 1 + C*N^17 + 3*N^9 ≤ log R * (4/5) := by
  have hp : 0 ≤ N := zero_le_one.trans h.npos
  have hc := mul_le_mul_of_nonneg_right h.cost (show 0 ≤ N^17 by positivity)
  linarith only [hc,h.log_lower,pow_le_pow_right₀ h.npos (by decide : 9 ≤ 18),
    one_le_pow₀ (n:=18) h.npos]

theorem fit_bound : exp (C*N^17) ≤ R^(N^2:ℝ) / 2 := by
  have h₁ : 1 ≤ N^2 := one_le_pow₀ h.npos
  have h₂ : log R ≤ log R * N^2 := le_mul_of_one_le_right (log_nonneg h.one_le) h₁
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), rpow_def_of_pos h.rpos]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [h₂,h.budget,one_le_pow₀ (n:=9) h.npos,log_nonneg h.one_le]

theorem small_grid : exp (-(R^(1/2:ℝ))) ≤ exp (-(3*N^9)) := by
  rw [exp_le_exp, neg_le_neg_iff, rpow_def_of_pos h.rpos]
  linarith only [h.log_lower, pow_le_pow_right₀ h.npos (by decide : 9 ≤ 18),
    one_le_pow₀ (n:=18) h.npos,add_one_le_exp (log R*(1/2))]

theorem short : 1/2/R < R^(-(1/5:ℝ)) := by
  rw [div_lt_iff₀ h.rpos, ← rpow_add_one h.rpos.ne']
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1)
    (one_le_rpow h.one_le (by norm_num))

theorem variation : 2 * exp (C*N^17) / R^(-(1/5:ℝ)) * (1/2 / R) ≤
    exp (-(3*N^9)) / 2 := by
  have hp := h.rpos
  rw [show 2 * exp (C*N^17) / R^(-(1/5:ℝ)) * (1/2 / R) =
      exp (C*N^17) / (R^(-(1/5:ℝ)) * R) by field_simp,
    ← rpow_add_one hp.ne', rpow_def_of_pos hp, ← exp_sub, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [h.budget]

end SampleReady

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
