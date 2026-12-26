module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Primitive
import Mathlib.MeasureTheory.Integral.Prod

/-! The commuting real primitives used to reverse an ordinary prefix.
This is the continuous signed analogue of Bridge.Chain.primitive_comm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Sector (continuous_section update_nonneg update_le)

namespace Transfer

abbrev Reading (V : Type) := C(V → ℝ, ℝ)

variable {V : Type} [DecidableEq V]

/-- Integrate the remaining squared radius at one site. -/
def hold (x : V) : Reading V →ₗ[ℝ] Reading V where
  toFun F := ⟨fun q => ∫ t in (0:ℝ)..q x, F (Function.update q x t),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q t => F (Function.update q x t))
      (F.continuous.comp (Prediction.Path.update_cont x)) (continuous_apply x)⟩
  map_add' F G := by
    ext q
    exact intervalIntegral.integral_add
      ((F.continuous.comp (continuous_section q x)).intervalIntegrable _ _)
      ((G.continuous.comp (continuous_section q x)).intervalIntegrable _ _)
  map_smul' c F := by
    ext q
    exact intervalIntegral.integral_const_mul _ _

theorem hold_apply (x : V) (F : Reading V) (q : V → ℝ) :
    hold x F q = ∫ t in (0:ℝ)..q x, F (Function.update q x t) := rfl

/-- Fubini for distinct sites, and the identity if the two sites coincide. -/
theorem hold_comm (x y : V) (F : Reading V) :
    hold x (hold y F) = hold y (hold x F) := by
  by_cases h : x = y
  · rw [h]
  ext q
  simp only [hold_apply, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun t u => F (Function.update (Function.update q x t) y u))]
  · simp_rw [Function.update_comm h]
  · have hc : Continuous fun p : ℝ × ℝ =>
        F (Function.update (Function.update q x p.1) y p.2) :=
      F.continuous.comp (((continuous_const (y := q)).update x continuous_fst).update y continuous_snd)
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

theorem hold_nonneg (x : V) (F : Reading V) {q : V → ℝ} (hq : 0 ≤ q)
    (h : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) : 0 ≤ hold x F q :=
  intervalIntegral.integral_nonneg (hq x) fun _ ht =>
    h _ (update_nonneg hq x ht.1) (update_le q x ht.2)

theorem hold_mono (x : V) {F G : Reading V} {q : V → ℝ} (hq : 0 ≤ q)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ G r) : hold x F q ≤ hold x G q := by
  rw [← sub_nonneg, ← ContinuousMap.sub_apply, ← map_sub]
  exact hold_nonneg _ _ hq fun r hr hr' => sub_nonneg.mpr (h r hr hr')

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
