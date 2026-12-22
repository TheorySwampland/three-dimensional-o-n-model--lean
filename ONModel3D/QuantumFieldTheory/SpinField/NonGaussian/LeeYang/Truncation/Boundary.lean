module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Disk

/-! The quotient with both boundary zeros restored has growth at most one power of the disk radius per inserted leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

theorem cap_le (hR : 0 < R) (hz : ‖z‖ = R) : ‖cap R z‖ ≤ 2 := by
  rw [cap_norm hR hz,div_mul_eq_mul_div,div_le_iff₀ hR]
  gcongr
  exact (Complex.abs_im_le_norm z).trans hz.le

theorem Control.boundary (h : Control p q k) (hk : 0 < k) (hr : 1 ≤ R) (hz : ‖z‖ = R) :
    ‖cap R z ^ k * (read q z / read p z)‖ ≤ (14*R)^k * ‖read q I / read p I‖ := by
  have hR : 0 < R := one_pos.trans_le hr
  rw [norm_mul,norm_pow,cap_norm hR hz,mul_pow,mul_assoc]
  by_cases hl : z.im = 0
  · rw [hl,abs_zero,zero_pow hk.ne',zero_mul,mul_zero]
    positivity
  have hh := h z hl (hz.symm ▸ hr)
  rw [hz] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2/R)^k)).trans ?_
  rw [← mul_assoc,← mul_pow,show 2/R * (7*R^2) = 14*R by field_simp;ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
