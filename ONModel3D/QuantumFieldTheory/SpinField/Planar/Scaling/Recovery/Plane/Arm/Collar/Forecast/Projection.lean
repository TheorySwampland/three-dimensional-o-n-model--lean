module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! The squared distance to a function of a smaller record splits at the
conditional expectation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory

theorem pythagoras {Ω : Type*} {m mΩ : MeasurableSpace Ω} {ν : @Measure Ω mΩ} [IsFiniteMeasure ν]
    (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hg' : StronglyMeasurable[m] g) :
    ∫ x, (f x - g x)^2 ∂ν =
      ∫ x, (f x - (ν[f | m]) x)^2 ∂ν + ∫ x, (g x - (ν[f | m]) x)^2 ∂ν := by
  let E := ν[f | m]
  have hE : MemLp E 2 ν := hf.condExp one_le_two
  have hu : StronglyMeasurable[m] (g - E) := hg'.sub stronglyMeasurable_condExp
  have ht : MemLp (g - E) 2 ν := hg.sub hE
  have h₀ : ∫ x, (g x - E x)*(f x - E x) ∂ν = 0 := by
    simp only [mul_sub]
    have h₁ : Integrable (fun x => (g x - E x)*f x) ν := ht.integrable_mul hf
    have h₂ : Integrable (fun x => (g x - E x)*E x) ν := ht.integrable_mul hE
    rw [integral_sub h₁ h₂]
    refine sub_eq_zero.mpr ?_
    exact (integral_condExp hm).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hu
        (ht.integrable_mul hf) (hf.integrable one_le_two)))
  have hfe : MemLp (f - E) 2 ν := hf.sub hE
  have h₁ : Integrable (fun x => (f x - E x)^2) ν := hfe.integrable_sq
  have h₂ : Integrable (fun x => (g x - E x)^2) ν := ht.integrable_sq
  have h₃ : Integrable (fun x => (g x - E x)*(f x - E x)) ν := ht.integrable_mul hfe
  refine Eq.trans ?_ (integral_add h₁ h₂)
  calc
    _ = ∫ x, (f x - E x)^2 + (g x - E x)^2 - 2*((g x - E x)*(f x - E x)) ∂ν :=
      integral_congr_ae (.of_forall fun _ => by ring)
    _ = _ := by
      refine (integral_sub (h₁.add h₂) (h₃.const_mul 2)).trans ?_
      simp only [integral_const_mul,h₀,mul_zero,sub_zero,Pi.add_apply]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
