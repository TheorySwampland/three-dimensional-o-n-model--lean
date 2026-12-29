module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Branch
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! Interior evaluation after the two-tip fractional linear action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Plane (H wave factor turn)

variable {a b : ℝ}

def kernel (a b q : ℝ) (w : ℂ) (x : ℝ) :=
  factor q w * (↑((a+b)^(q/2)) : ℂ) * Complex.exp (I * turn a b w * x)

theorem kernel_measurable (a b q : ℝ) (z : ℂ) :
    Measurable (fun p : ℝ × ℝ => kernel a b q (z*p.1) p.2) := by
  unfold kernel factor turn
  fun_prop

theorem turn_up (ha : 0 < a+b) (hz : 0 < z.im) :
    0 < (turn a b z).im := by
  have hn : 1+z ≠ 0 := fun e => hz.ne (by simpa using (congrArg im e).symm)
  have h : 0 < (a+b)*z.im / normSq (1+z) :=
    div_pos (mul_pos ha hz) (normSq_pos.mpr hn)
  refine h.trans_eq ?_
  rw [turn,div_im]
  simp only [add_im,add_re,one_im,one_re,sub_im,sub_re,im_ofReal_mul,re_ofReal_mul,
    ofReal_re,ofReal_im]
  ring

theorem kernel_open (hq : 0 < q) (ha : 0 < a+b) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    {T : H q →L[ℂ] H q} (hT : ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w))
    (hz : 0 < z.im) :
    ⇑(T (vector q g z)) =ᵐ[weight q] fun x : ℝ =>
      ∫ y : ℝ, (g y : ℂ) * kernel a b q (z*y) x := by
  have hi := piece_integrable hq hg.continuous hc hp hz
  rw [vector_open hq hg hc hp hz,← T.integral_comp_comm hi]
  refine integral_apply (F := fun y x => (g y:ℂ) * kernel a b q (z*y) x)
    (T.integrable_comp hi)
    ((continuous_ofReal.comp (hg.continuous.comp continuous_fst)).measurable.mul
      (kernel_measurable a b q z)) ?_
  filter_upwards with y
  by_cases hy : y ∈ tsupport g
  · have hw : 0 < (z*y).im := by simpa using mul_pos hz (show 0 < y from hp hy)
    have hu : 0 < (-I*turn a b (z*y)).re := by simpa using turn_up ha hw
    rw [piece,map_smul,hT _ hw,smul_smul,smul_smul,mul_assoc]
    filter_upwards [Lp.coeFn_smul ((g y:ℂ) * (factor q (z*y) * (↑((a+b)^(q/2)) : ℂ)))
      (wave q (-I*turn a b (z*y))),Plane.wave_value hq hu] with x hx hu'
    rw [hx,Pi.smul_apply,smul_eq_mul,hu',Plane.point,kernel,neg_mul,neg_mul,neg_neg,mul_assoc]
  simp [piece,image_eq_zero_of_notMem_tsupport hy]
  exact Lp.coeFn_zero ℂ 2 (weight q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
