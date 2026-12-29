module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Density
import Mathlib.Tactic.Linarith

/-! # Conditional laws written on independent spins

The conditional law of the spins on one set given the spins on another
is a density times Haar measure. Sampling it at the actual record and
gluing returns the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

variable {S T R : Finset Site} {F : Config → ℝ} {σ τ ρ : Config}

theorem blend_comm (h : Disjoint S T) (σ τ ρ : Config) :
    blend S σ (blend T τ ρ) = blend T τ (blend S σ ρ) := by
  funext x
  by_cases hs : x ∈ S
  · have ht := Finset.disjoint_left.mp h hs
    rw [blend_of_mem hs,blend_of_notMem ht,blend_of_mem hs]
  rw [blend_of_notMem hs]
  by_cases ht : x ∈ T
  · rw [blend_of_mem ht,blend_of_mem ht]
  rw [blend_of_notMem ht,blend_of_notMem ht,blend_of_notMem hs]

theorem continuous_fill_left (S : Finset Site) (ρ : Config) : Continuous fun σ => blend S σ ρ :=
  (continuous_blend S).comp (Continuous.prodMk_left ρ)

/-- Change a configuration away from the support of an observation. -/
theorem blend_off {D : Set Site} (hd : DependsOn F D) (h : ∀ x ∈ D, x ∉ S) :
    F (blend S σ τ) = F τ := hd fun x hx => blend_of_notMem (h x hx)

theorem integral_fiber (h : Disjoint S T) (hd : DependsOn F ((S ∪ T : Finset Site) : Set Site))
    (ρ : Config) : (∫ σ, F (blend T σ ρ) ∂haar) = mean S F ρ := by
  refine integral_congr_ae (.of_forall fun σ => hd fun x hx => ?_)
  by_cases ht : x ∈ T
  · rw [blend_of_mem ht,blend_of_notMem (Finset.disjoint_right.mp h ht)]
  rw [blend_of_notMem ht,blend_of_mem ((Finset.mem_union.mp hx).resolve_right ht)]

theorem integral_out (S : Finset Site) (hf : Continuous F) :
    (∫ ρ, ∫ σ, F (blend S σ ρ) ∂haar ∂haar) = ∫ σ, F σ ∂haar := by
  have h := integral_integral_swap (μ := haar) (ν := haar) (f := fun σ ρ => F (blend S σ ρ))
    (integrable_pair (hf.comp (continuous_blend S)))
  exact h.symm.trans (integral_blend S hf)

namespace Weight

variable (w : Weight)

/-- Conditional density of the spins on `T` at a fixed record on `S`. -/
def slope (S T : Finset Site) (ρ σ : Config) : ℝ := w.dens (S ∪ T) (blend T σ ρ) / w.dens S ρ

theorem slope_pos (S T : Finset Site) (ρ σ : Config) : 0 < w.slope S T ρ σ :=
  div_pos (w.dens_pos _ _) (w.dens_pos _ _)

theorem continuous_slope (S T : Finset Site) (ρ : Config) : Continuous (w.slope S T ρ) :=
  ((w.continuous_dens _).comp (continuous_fill_left T ρ)).div_const _

/-- Conditional law of the spins on `T` given those of `ρ` on `S`. -/
def law (S T : Finset Site) (ρ : Config) : Measure Config :=
  haar.withDensity fun σ => ENNReal.ofReal (w.slope S T ρ σ)

theorem integral_slope (h : Disjoint S T) (ρ : Config) : (∫ σ, w.slope S T ρ σ ∂haar) = 1 := by
  simp only [slope]
  rw [integral_div,integral_fiber h (w.dens_depends _),w.mean_dens Finset.subset_union_left]
  exact div_self (w.dens_pos S ρ).ne'

theorem law_probability (h : Disjoint S T) (ρ : Config) : IsProbabilityMeasure (w.law S T ρ) := by
  constructor
  rw [law,withDensity_apply _ .univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable (w.continuous_slope S T ρ) haar)
      (.of_forall fun σ => (w.slope_pos S T ρ σ).le),w.integral_slope h,ENNReal.ofReal_one]

theorem integral_law (S T : Finset Site) (ρ : Config) (F : Config → ℝ) :
    (∫ σ, F σ ∂w.law S T ρ) = ∫ σ, w.slope S T ρ σ * F σ ∂haar := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (w.continuous_slope S T ρ).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w.slope_pos S T ρ _).le,smul_eq_mul]

theorem setIntegral_law (S T : Finset Site) (ρ : Config) (F : Config → ℝ) {E : Set Config}
    (he : MeasurableSet E) :
    (∫ σ in E, F σ ∂w.law S T ρ) = ∫ σ in E, w.slope S T ρ σ * F σ ∂haar := by
  rw [law,setIntegral_withDensity_eq_setIntegral_toReal_smul
    (w.continuous_slope S T ρ).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ he]
  simp only [ENNReal.toReal_ofReal (w.slope_pos S T ρ _).le,smul_eq_mul]

theorem law_real (S T : Finset Site) (ρ : Config) {E : Set Config} (he : MeasurableSet E) :
    (w.law S T ρ).real E = ∫ σ in E, w.slope S T ρ σ ∂haar := by
  rw [measureReal_def,law,withDensity_apply _ he,
    ← ofReal_integral_eq_lintegral_ofReal (integrable (w.continuous_slope S T ρ) haar).integrableOn
      (.of_forall fun σ => (w.slope_pos S T ρ σ).le),
    ENNReal.toReal_ofReal (integral_nonneg fun σ => (w.slope_pos S T ρ σ).le)]

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
