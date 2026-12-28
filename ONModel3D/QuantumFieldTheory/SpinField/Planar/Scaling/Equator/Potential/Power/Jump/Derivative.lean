module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Derivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Bound the angular derivative by the mean endpoint excess. The
comparison is made before taking a one-sided difference quotient,
so no derivative of the endpoint reading is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power.Jump

variable {M U : ℝ → ℝ → ℝ → ℝ} {B p s t : ℝ}

private theorem comparison (h : Sector M U B) (hp : 0 < p) (hi : Inner M (law p) B)
    (hs : Real.exp s ≤ B) (ht : t ≤ s) (x y : ℝ) :
    read p (fun u => M u x y) s ≤ Real.exp (t-s) * read p (fun u => M u x y) t +
      (1 - Real.exp (t-s)) * read p (fun u => U u x y) s := by
  have hv : Real.exp s ∈ Ioc 0 B := ⟨Real.exp_pos _, hs⟩
  have hw : Real.exp t ∈ Ioc 0 B := ⟨Real.exp_pos _, (Real.exp_le_exp.mpr ht).trans hs⟩
  have ha : Real.exp (t-s) ∈ Ioc 0 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht)⟩
  have hi₁ := (hi.integrable _ hw x y).const_mul (Real.exp (t-s))
  have hi₂ := (integrable h hp hi hv x y).const_mul (1 - Real.exp (t-s))
  unfold read
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi₁ hi₂]
  apply integral_mono_ae (hi.integrable _ hv x y) (hi₁.add hi₂)
  filter_upwards [hi.support] with r hr
  have hu : Real.exp s * r ∈ Ioc 0 B := ⟨mul_pos hv.1 hr.1,
    (mul_le_of_le_one_right hv.1.le hr.2).trans hs⟩
  have hh := scale h hu ha x y
  rw [← mul_assoc (Real.exp (t-s)) (Real.exp s), ← Real.exp_add, sub_add_cancel] at hh
  exact hh

theorem price_le (h : Sector M U B) (hp : 0 < p) (hi : Inner M (law p) B)
    (hm : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2))
    (hs : Real.exp s < B) (x y : ℝ) :
    p * (M (Real.exp s) x y - read p (fun u => M u x y) s) ≤
      read p (fun u => U u x y) s - read p (fun u => M u x y) s := by
  let H := read p (fun u => M u x y)
  let J := read p (fun u => U u x y) s
  have hx : Measurable (fun u => M u x y) :=
    hm.comp (show Measurable (fun u : ℝ => ((x, y), u)) from
      measurable_const.prodMk measurable_id)
  have hd : HasDerivAt H (p * (M (Real.exp s) x y - H s)) s :=
    hasDerivAt_read hp hx (h.continuousAt ⟨Real.exp_pos _, hs⟩ x y)
      (hi.integrable _ ⟨Real.exp_pos _, hs.le⟩ x y)
  have he := (((hasDerivAt_id' s).sub_const s).exp.mul (hd.sub_const J)).tendsto_slope_zero_left
  simp only [Pi.mul_apply, sub_self, Real.exp_zero, one_mul,
    smul_eq_mul] at he
  have hn : H s - J + p * (M (Real.exp s) x y - H s) ≤ 0 := by
    refine le_of_tendsto he ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v < 0 := hv
    refine mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hv'.le) (sub_nonneg.mpr ?_)
    have hh : H s ≤ Real.exp (s+v-s) * H (s+v) + (1 - Real.exp (s+v-s)) * J :=
      comparison h hp hi hs.le (add_le_of_nonpos_right hv'.le) x y
    linarith only [hh]
  change p * (M (Real.exp s) x y - H s) ≤ J - H s
  linarith only [hn]

end Power.Jump

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
