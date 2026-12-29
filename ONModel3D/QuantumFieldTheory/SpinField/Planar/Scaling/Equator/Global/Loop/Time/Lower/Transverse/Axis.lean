module

public import UniqueCFT.Conformal.Spectrum.Unique
public import UniqueCFT.Conformal.Modular.Inclusion.Positive
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The boundary form of a contractive holomorphic axis is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

include ha

theorem real_cont (x : H) : Continuous (fun t : ℝ => V t x) := by
  have h : Continuous (fun t : ℝ => D.act t x) :=
    (D.upper x).cont.comp_continuous continuous_ofReal (by simp)
  simp only [ha] at h
  exact h

theorem axis_translate {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : H) :
    D.act (z+t) x = D.act z (V t x) := by
  refine ((D.upper x).shift (show 0 ≤ (t : ℂ).im by simp)).unique
    (D.upper (V t x)) (fun r => ?_) hz
  rw [← ofReal_add,ha,ha,V.add]
  rfl

theorem axis_derivative (hx : HasDerivAt (fun t : ℝ => V t x) y 0)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => D.act w x) (D.act z y) z := by
  let F := fun w => D.act w x
  have hd : HasDerivAt F (deriv F z) z :=
    ((D.upper x).hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).hasDerivAt
  have hs : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).const_add z
  have h₁ : HasDerivAt (fun t : ℝ => F (z + t)) (deriv F z) 0 := by
    have hh : HasDerivAt F (deriv F z) (z + ((0 : ℝ) : ℂ)) := by simpa using hd
    simpa only [Function.comp_def,one_smul] using hh.scomp (h := fun t : ℝ => z + (t:ℂ)) 0 hs
  have h₂ := ((D.act z).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hx
  have he : deriv F z = D.act z y := by
    simp only [F,axis_translate ha hz.le] at h₁
    exact h₁.unique h₂
  rwa [he] at hd

theorem vertical_derivative (hx : HasDerivAt (fun t : ℝ => V t x) y 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => D.act (vertical s) x) (I • D.act (vertical t) y) t := by
  have hv : HasDerivAt vertical I t := by
    simpa [vertical] using! (ofRealCLM.hasDerivAt (x := t)).mul_const I
  exact (axis_derivative ha hx (z := vertical t) (by simpa using ht)).scomp t hv

theorem edge_derivative (hx : HasDerivAt (fun t : ℝ => V t x) y 0) :
    HasDerivWithinAt (fun s : ℝ => D.act (vertical s) x) (I • y) (Ici 0) 0 := by
  have hv (u : H) : ContinuousWithinAt (fun s => D.act (vertical s) u) (Ioi 0) 0 := by
    have hc : ContinuousOn (fun s => D.act (vertical s) u) (Ici (0 : ℝ)) :=
      (D.upper u).cont.comp (continuous_ofReal.mul continuous_const).continuousOn
        (fun _ ht => by simpa using ht)
    exact (hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun s hs => (vertical_derivative ha hx hs).differentiableAt.differentiableWithinAt)
    (hv x) self_mem_nhdsWithin
  have he : D.act (vertical 0) y = y := by
    rw [show vertical 0 = ((0:ℝ):ℂ) by simp [vertical],ha,V.zero]
    rfl
  have h := (hv y).tendsto.const_smul I
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (vertical_derivative ha hx hs).deriv.symm

theorem positive (hx : HasDerivAt (fun t : ℝ => V t x) y 0) :
    0 ≤ (inner ℂ x y).im := by
  have hd := (edge_derivative ha hx).mono Ioi_subset_Ici_self
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hd
  have h := continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (𝕜 := ℂ)
    (x := x) ht)
  have h₀ : D.act (vertical 0) x = x := by
    rw [show vertical 0 = ((0:ℝ):ℂ) by simp [vertical],ha,V.zero]
    rfl
  have hu : (inner ℂ x (I • y)).re ≤ 0 := by
    apply le_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change (inner ℂ x (slope (fun s => D.act (vertical s) x) 0 t)).re ≤ 0
    rw [slope_def_module,sub_zero,h₀,← Complex.coe_smul,inner_smul_right,inner_sub_right,
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht'))
    apply sub_nonpos.mpr
    rw [inner_self_eq_norm_sq_to_K]
    have hb := (re_le_norm _).trans ((norm_inner_le_norm x _).trans
      (mul_le_mul_of_nonneg_left (D.contract (show 0 ≤ (vertical t).im by
        simpa using (le_of_lt ht')) x) (norm_nonneg x)))
    simpa [sq] using hb
  simpa [inner_smul_right] using hu

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
