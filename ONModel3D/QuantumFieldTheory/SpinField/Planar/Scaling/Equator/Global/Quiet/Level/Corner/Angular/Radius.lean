module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A formula for the radial difference quotient of a small rotation.
After the factor h is removed it is continuous at h = 0, away from the
origin of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular

open Filter Metric Real Set
open scoped Topology ComplexConjugate

variable {a b α β c d r s t h B C K L ε : ℝ} {v z : ℂ}

def numerator (v : ℂ) (h : ℝ) (z : ℂ) : ℝ :=
  2*(v*z).re*(1+‖z‖^2/4) + h*‖v‖^2*(1-‖z‖^4/16)

def radialSpeed (v : ℂ) (h : ℝ) (z : ℂ) : ℝ :=
  numerator v h z / (‖denom v h z‖^2 * (‖spin v h z‖ + ‖z‖))

private theorem top_norm (v z : ℂ) (h : ℝ) :
    ‖z+h*conj v‖^2 = ‖z‖^2 + h^2*‖v‖^2 + 2*h*(v*z).re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_mul,
    Complex.normSq_ofReal,Complex.normSq_conj,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    mul_comm z,mul_assoc (h:ℂ),Complex.re_ofReal_mul]
  ring

private theorem denom_norm (v z : ℂ) (h : ℝ) :
    ‖denom v h z‖^2 = 1 + h^2*‖v‖^2*‖z‖^2/16 - h*(v*z).re/2 := by
  rw [denom,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,one_mul,
    Complex.conj_re,Complex.normSq_div,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.normSq_ofNat,Complex.div_ofNat_re,mul_assoc (h:ℂ),Complex.re_ofReal_mul]
  ring

theorem radialSpeed_eq (hz : z ≠ 0) (hd : denom v h z ≠ 0) :
    h * radialSpeed v h z = ‖spin v h z‖ - ‖z‖ := by
  have hn := norm_pos_iff.mpr hz
  have hb := norm_pos_iff.mpr hd
  have he : ‖spin v h z‖^2 * ‖denom v h z‖^2 = ‖z + h*conj v‖^2 := by
    rw [spin,norm_div,div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hb).ne']
  rw [radialSpeed,← mul_div_assoc,div_eq_iff (by positivity)]
  rw [top_norm] at he
  unfold numerator
  linarith only [he,congrArg (fun u : ℝ => u * ‖z‖^2) (denom_norm v z h)]

theorem continuousAt_radialSpeed (v : ℂ) (hz : z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => radialSpeed v p.1 p.2) (0,z) := by
  have ht : Continuous (fun p : ℝ × ℂ => numerator v p.1 p.2) := by
    unfold numerator
    fun_prop
  refine ht.continuousAt.div (((continuous_denom v).continuousAt.norm.pow 2).mul
    ((continuousAt_spin v z).norm.add continuousAt_snd.norm)) ?_
  simp only [denom_zero,spin_zero,norm_one,one_pow,one_mul]
  exact (add_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hz)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular
