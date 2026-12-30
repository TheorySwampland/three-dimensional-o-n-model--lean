module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The time difference quotient moves heat between bra and ket. Its
derivative is the Wick rotation of the derivative of the negative energy
density along real time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial (Shift Clock arrow)
open Equator.Rigid.Special.Radial (energy time orbit mem_orbit)
open Equator.Rigid.Special.Radial.Passage (heat_derivative)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {x y : H}

variable {heat : ℝ → H →L[ℂ] H} {d w : ℝ}

theorem timed_pair (hc : Clock (time R) heat)
    (hs : ∀ a, 0 < a → ∀ x y, ⟪heat a x,y⟫_ℂ = ⟪x,heat a y⟫_ℂ)
    (hw : 0 < w) (hd : w < d)
    {A B : H →L[ℂ] H} (h : A * heat w = heat w * B) (x y : H) :
    ⟪heat d x,A (heat d y)⟫_ℂ = ⟪heat (d+w) x,B (heat (d-w) y)⟫_ℂ := by
  have he : heat d y = heat w (heat (d-w) y) := by
    have h₁ := DFunLike.congr_fun (hc.add w (d-w) hw.le (sub_nonneg.mpr hd.le)) y
    rw [add_sub_cancel] at h₁
    exact h₁
  have he' : heat (d+w) x = heat w (heat d x) := by
    rw [add_comm,hc.add w d hw.le (hw.trans hd).le]
    rfl
  rw [he,he',hs w hw]
  exact congrArg (inner ℂ (heat d x)) (DFunLike.congr_fun h _)

private theorem tangent (hx : x ∈ orbit (time R)) :
    HasDerivAt (fun s : ℝ => time R (-s) x)
      ((-Complex.I) • energy (time R) x) 0 := by
  have hd := ((mem_orbit.mp hx).differentiable (by simp) (-(0:ℝ))).hasDerivAt
  have ht := hd.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  rw [energy,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  simpa only [neg_zero,neg_one_smul,Function.comp_def] using ht

theorem vertical (hc : Clock (time R) heat) (hR : Shift R) (hd : 0 < d)
    {B : H →L[ℂ] H} {z : ℂ}
    (hz : HasDerivAt (fun s : ℝ =>
      -⟪time R (-s) (heat d x),B (time R (-s) (heat d y))⟫_ℂ) z 0) :
    HasDerivAt (fun s => heat (d+s) x) (-energy (time R) (heat d x)) 0 ∧
    HasDerivAt (fun s => heat (d-s) y) (energy (time R) (heat d y)) 0 ∧
    HasDerivAt (fun s => ⟪heat (d+s) x,B (heat (d-s) y)⟫_ℂ) (-Complex.I * z) 0 := by
  let u := heat d x
  let v := heat d y
  let E := energy (time R)
  have hu : HasDerivAt (fun s => heat (d+s) x) (-E u) 0 := by
    have h : 0 < d+(0:ℝ) := by simpa using hd
    simpa only [add_zero] using (heat_derivative hc h x).comp_const_add d 0
  have hv : HasDerivAt (fun s => heat (d-s) y) (E v) 0 := by
    have h : 0 < d-(0:ℝ) := by simpa using hd
    simpa only [sub_zero,neg_one_smul,neg_neg,Function.comp_def] using
      (heat_derivative hc h y).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_sub d)
  have hb := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  refine ⟨hu,hv,(hu.inner ℂ hb).congr_deriv ?_⟩
  have hz' := hz.unique (((tangent (hc.regular d hd x)).inner ℂ
    ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (tangent (hc.regular d hd y)))).neg)
  have h₀ : time R 0 = 1 := hR.zero
  simp only [Function.comp_apply,neg_zero,h₀] at hz'
  change z = -(⟪u,B ((-Complex.I) • E v)⟫_ℂ + ⟪(-Complex.I) • E u,B v⟫_ℂ) at hz'
  have he : z = Complex.I * (⟪u,B (E v)⟫_ℂ + ⟪-E u,B v⟫_ℂ) := by
    rw [hz',map_smul,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,inner_neg_left]
    ring
  change ⟪heat (d+0) x,B (E v)⟫_ℂ + ⟪-E u,B (heat (d-0) y)⟫_ℂ = _
  rw [he,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,add_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve
end
