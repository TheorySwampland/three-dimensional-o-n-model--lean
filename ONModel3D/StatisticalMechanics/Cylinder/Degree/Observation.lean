module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! A real matrix monomial detects the real part of a complex coefficient.
For the observation at the inverse group element we can prescribe the value
one at the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

open MeasureTheory
open scoped ENNReal

theorem exists_entry {f : GroupO N → ℂ} (hf : Continuous f) (h₁ : (f 1).re ≠ 0) :
    ∃ n : ℕ, ∃ i j : Fin n → Fin N, (∫ g, entry g i j * f g ∂Measure.haar) ≠ 0 := by
  let q : C(GroupO N,ℝ) := ⟨fun g => (f g).re,Complex.continuous_re.comp hf⟩
  obtain ⟨n,i,j,hu⟩ := exists_monomial Measure.haar q h₁
  have hi : Integrable (fun g => entry g i j * f g) Measure.haar :=
    ((continuous_entry i j).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨n,i,j,fun hz => hu ?_⟩
  have he := Complex.reCLM.integral_comp_comm hi
  rw [hz,map_zero] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change monomial i j g * (f g).re = (entry g i j * f g).re
  rw [← ofReal_monomial,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def observe (R : Action N d) (v : Carrier d) (g : GroupO N) := R g⁻¹ v 0

theorem continuous_observe (hR : IsType R) (v : Carrier d) : Continuous (observe R v) :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin d)).continuous.comp
    ((hR.2.1 v).comp continuous_inv)

theorem observe_mul (R : Action N d) (v : Carrier d) (h g : GroupO N) :
    observe R (R h v) (h*g) = observe R v g := by
  have he : R (h*g)⁻¹ (R h v) = R g⁻¹ v := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [observe,he,observe]

theorem exists_observation (hR : IsType R) :
    ∃ n : ℕ, ∃ i j : Fin n → Fin N, ∃ v : Carrier d,
      (∫ g, entry g i j * observe R v g ∂Measure.haar) ≠ 0 := by
  let v : Carrier d := WithLp.toLp 2 (fun _ => 1)
  have he : observe R v 1 = 1 := by
    rw [observe,inv_one,map_one]
    rfl
  obtain ⟨n,i,j,h⟩ := exists_entry (continuous_observe hR v) (by rw [he]; simp)
  exact ⟨n,i,j,v,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
