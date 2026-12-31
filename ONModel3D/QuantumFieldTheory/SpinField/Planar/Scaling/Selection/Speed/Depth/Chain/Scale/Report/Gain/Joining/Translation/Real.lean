module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith

/-! A germ real on the real axis stays real on the full common disk. Every microscopic weight then lies between one half and three halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric

theorem RealNear.on_disk {f : ℂ → ℂ} {δ t : ℝ} (h : RealNear f)
    (hf : DifferentiableOn ℂ f (ball 0 δ)) (ht : |t| < δ) : (f t).im = 0 := by
  have hz : (t:ℂ) ∈ ball 0 δ := by simpa [Real.norm_eq_abs] using ht
  have ha := hf.analyticOnNhd isOpen_ball 0 (mem_ball_self ((abs_nonneg t).trans_lt ht))
  have hs := Complex.imCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hf hz)
  refine hs.unique (hasSum_zero.congr_fun fun k => ?_)
  simp only [Complex.imCLM_apply,smul_eq_mul,sub_zero]
  rw [mul_left_comm,← Complex.ofReal_pow,Complex.im_ofReal_mul,
    show ((k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0).im = 0 from h.im ha k,mul_zero]

variable {A : Type} [MeasurableSpace A] {T : Tilt A} {δ K t : ℝ}

theorem Tilt.Disk.half (h : T.Disk δ K) (ht : |t| < δ) (i : Site) (a : A) :
    1/2 ≤ (1 + T.u i a t).re ∧ (1 + T.u i a t).re ≤ 3/2 := by
  have hz : (t:ℂ) ∈ ball 0 δ := by simpa [Real.norm_eq_abs] using ht
  have he := (Complex.abs_re_le_norm _).trans ((h.bound i a _ hz).trans
    ((mul_le_mul_of_nonneg_left (by simpa using ht.le : ‖(t:ℂ)‖ ≤ δ) h.price).trans h.small))
  have ha := he.trans (Real.log_le_sub_one_of_pos (by norm_num))
  rw [Complex.add_re,Complex.one_re]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]

theorem Tilt.Disk.positive (h : T.Disk δ K) (ht : |t| < δ) : Positive T t := by
  intro i _ a
  exact ⟨(T.real i a).on_disk (h.smooth i a) ht,
    (by norm_num : (0:ℝ)<1/2).trans_le (h.half ht i a).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
