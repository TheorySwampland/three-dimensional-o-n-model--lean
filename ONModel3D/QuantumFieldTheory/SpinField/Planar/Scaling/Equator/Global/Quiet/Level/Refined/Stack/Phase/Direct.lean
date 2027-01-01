module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Band
import Mathlib.Tactic.Linarith

/-! At the bearing of a band point the unperturbed radius
already provides a good approximation on every support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

theorem polar (v : Sites g r) (z : ℂ) :
    z - g.center r = dist z (g.center r) • rotate g r (bearing g r z) := by
  rw [← local_norm v z,rotate,bearing,smul_add,smul_smul,smul_smul,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,normal_eq]
  have he : localPoint g r z * ray g r = z - g.center r := by
    rw [localPoint,mul_assoc,Complex.conj_mul',ray_unit v.pos v.start,Complex.ofReal_one,
      one_pow,mul_one]
  conv_lhs => rw [← he]
  rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

theorem direct (v : Sites g r) (hb : b ∈ Ioc (0:ℝ) (1/10^6)) (hj : |j| ≤ b)
    (hz : inBand g r b z) : dist z (P g r j (bearing g r z)) ≤ 10*b := by
  have hs := size_range v j
  have ht := abs_le.mp (radius v hb.1 hz)
  have hd : |dist z (g.center r) - size g r j| ≤ 3*b := by
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,hs.1,hs.2,hj,hb.1]
  have he : z - P g r j (bearing g r z) =
      (dist z (g.center r) - size g r j) • rotate g r (bearing g r z) - j • normal g r := by
    rw [sub_smul,← polar v,P,axis]
    abel
  rw [dist_eq_norm,he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,rotate_unit v.pos v.start,normal_unit v.pos v.start,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one]
  linarith only [hd,hj,hb.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
