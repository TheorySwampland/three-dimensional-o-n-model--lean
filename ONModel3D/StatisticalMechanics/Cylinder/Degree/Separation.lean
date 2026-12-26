module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Polynomial
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! A continuous real function nonzero at the identity is detected by one
product of matrix entries. Haar measure need not be normalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

open MeasureTheory
open scoped ENNReal

variable (μ : Measure (GroupO N)) [IsFiniteMeasure μ]

theorem pairing_continuous (f : C(GroupO N,ℝ)) :
    Continuous fun q : C(GroupO N,ℝ) => ∫ g, q g * f g ∂μ := by
  have hm : Continuous (fun q : C(GroupO N,ℝ) => q*f) :=
    continuous_id.mul continuous_const
  have hu := MeasureTheory.continuous_integral.comp
    ((ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous.comp hm)
  exact hu.congr fun q => integral_congr_ae ((q*f).coeFn_toLp (p := 1) (𝕜 := ℝ) μ)

theorem integral_zero_span (f : C(GroupO N,ℝ))
    (h : ∀ n : ℕ, ∀ i j : Fin n → Fin N, (∫ g, monomial i j g * f g ∂μ) = 0)
    (q : C(GroupO N,ℝ)) (hq : q ∈ Submodule.span ℝ (products N : Set C(GroupO N,ℝ))) :
    (∫ g, q g * f g ∂μ) = 0 := by
  have hi (p : C(GroupO N,ℝ)) : Integrable (fun g => p g * f g) μ :=
    (p.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n,i,j,rfl⟩ := hp
    exact h n i j
  | zero => simp
  | add p r _ _ hp hr =>
    simp only [ContinuousMap.add_apply,add_mul,integral_add (hi p) (hi r),hp,hr,zero_add]
  | smul c p _ hp =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,hp,mul_zero]

theorem exists_monomial [μ.IsOpenPosMeasure] (f : C(GroupO N,ℝ)) (hf : f 1 ≠ 0) :
    ∃ n : ℕ, ∃ i j : Fin n → Fin N, (∫ g, monomial i j g * f g ∂μ) ≠ 0 := by
  by_contra! hz
  have hs := isClosed_eq (pairing_continuous μ f) (continuous_const (y := (0:ℝ)))
  have hu : (∫ g, f g * f g ∂μ) = 0 :=
    closure_minimal (fun q hq => integral_zero_span μ f hz q hq) hs (dense_products N f)
  have hp : Continuous (fun g => f g * f g) := f.continuous.mul f.continuous
  have hi : Integrable (fun g => f g * f g) μ :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := hp.isOpen_support.measure_pos μ ⟨1,mul_ne_zero hf hf⟩
  exact hu.not_gt ((integral_pos_iff_support_of_nonneg (fun g => mul_self_nonneg _) hi).mpr ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
