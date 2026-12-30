module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the displacement of the contact frame relative to the
fixed chord length. The contact stays well inside the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set Matrix WithLp
open scoped RealInnerProductSpace

theorem norm_skew_le (x y : Space) : ‖skew x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,← real_inner_self_eq_norm_sq,skew_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem skew_sub (x y a b : Space) :
    skew x y - skew a b = skew (x-a) y + skew a (y-b) := by
  simp only [skew,ofLp_sub,map_sub,LinearMap.sub_apply,toLp_sub]
  abel

namespace Frame

variable (f : Frame) {p : ℝ × ℝ} {w t : ℝ}

theorem contact_offset (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    ((pair w t p).1 - (pair w t p).2) • (f.contact p w t - f.base) =
    t • (f.anchor p.1 w (-1) - f.base) - clock p w t • (f.anchor p.2 w 1 - f.base) := by
  rw [smul_sub,contact,smul_inv_smul₀ (pair_ne hp hw ht)]
  simp only [pair,rail,pole]
  module

theorem contact_bound (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    ‖f.contact p w t - f.base‖ ≤ 15*t*w := by
  have h := congrArg norm (f.contact_offset hp hw ht)
  have hs := clock_bounds hp hw ht
  have h₀ : 0 ≤ clock p w t := (div_nonneg ht.1 zero_le_two).trans hs.1
  have hu := h.trans_le (norm_sub_le ..)
  rw [norm_smul,Real.norm_eq_abs,norm_smul,norm_smul,Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg h₀,anchor_distance f hp.1 hw (by norm_num),
    anchor_distance f hp.2.1 hw (by norm_num)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hs.2 hw.1,
    mul_le_mul_of_nonneg_right (pair_gap hp hw ht) (norm_nonneg (f.contact p w t - f.base))]

theorem upright_bound (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    ‖f.upright p w t - f.normal‖ ≤ 166*t*w := by
  have he : f.upright p w t - f.normal =
      t • (f.anchor p.1 w (-1) - f.base) -
      (pair w t p).1 • (f.contact p w t - f.base) := by
    simp only [upright,rail,pole,pair]
    module
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht.1,anchor_distance f hp.1 hw (by norm_num),
    norm_smul,Real.norm_eq_abs]
  linarith only [mul_le_mul (pair_bounds hp hw ht).1 (f.contact_bound hp hw ht)
    (norm_nonneg _) (by norm_num)]

theorem tangent_bound (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    ‖(f.moved hp hw ht).tangent - f.tangent‖ ≤ 181*t*w := by
  have hh : |f.hand| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,f.hh,one_pow]
  let g := f.moved hp hw ht
  change ‖f.hand • skew g.normal g.base - f.hand • skew f.normal f.base‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,hh,one_mul,skew_sub]
  refine (norm_add_le ..).trans ((add_le_add (norm_skew_le ..) (norm_skew_le ..)).trans ?_)
  rw [g.norm_base,f.norm_normal,mul_one,one_mul]
  exact (add_le_add (f.upright_bound hp hw ht) (f.contact_bound hp hw ht)).trans_eq (by ring)

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
