module

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Realize a pair of real vectors by its evaluations on the
real dual. The induced norm is compatible with the complex
scalar action and preserves the original real norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Test (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

abbrev planes (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] := Submodule ℂ V

def hull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    planes (Test E →L[ℝ] ℂ) where
  carrier := {z | ∃ x y : E, ∀ f : Test E, (z f).re = f x ∧ (z f).im = f y}
  zero_mem' := ⟨0,0,fun f => ⟨(map_zero f).symm,(map_zero f).symm⟩⟩
  add_mem' := by
    rintro z w ⟨x,y,hz⟩ ⟨u,v,hw⟩
    refine ⟨x+u,y+v,fun f => ?_⟩
    change (z f + w f).re = _ ∧ (z f + w f).im = _
    simp only [add_re,add_im,(hz f).1,(hz f).2,(hw f).1,(hw f).2,
      map_add,and_self]
  smul_mem' := by
    rintro c z ⟨x,y,hz⟩
    refine ⟨c.re • x - c.im • y,c.re • y + c.im • x,fun f => ?_⟩
    change (c * z f).re = _ ∧ (c * z f).im = _
    simp only [mul_re,mul_im,(hz f).1,(hz f).2,map_sub,map_add,map_smul,smul_eq_mul,and_self]

abbrev Hull (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(hull E)

theorem dual_ext {x y : E} (h : ∀ f : Test E, f x = f y) : x = y := by
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ (x-y)
  rw [map_sub,h f,sub_self] at hf
  exact sub_eq_zero.mp (norm_eq_zero.mp hf.symm)

def pair (x y : E) : Hull E :=
  ⟨ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ x) +
    I • ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ y),x,y,fun f => by
      change ((f x:ℂ)+I*(f y:ℂ)).re = _ ∧ ((f x:ℂ)+I*(f y:ℂ)).im = _
      simp⟩

theorem pair_apply (x y : E) (f : Test E) : (pair x y).val f = (f x:ℂ)+I*(f y:ℂ) := rfl

theorem pair_surjective (z : Hull E) : ∃ x y : E, pair x y = z := by
  obtain ⟨x,y,hxy⟩ := z.property
  refine ⟨x,y,Subtype.ext (ContinuousLinearMap.ext fun f => ?_)⟩
  rw [pair_apply,← (hxy f).1,← (hxy f).2,mul_comm I,re_add_im]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
