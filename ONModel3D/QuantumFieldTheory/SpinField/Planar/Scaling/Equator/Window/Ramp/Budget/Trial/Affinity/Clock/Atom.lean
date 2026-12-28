module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The probability of a separated pair of records is the product
of its two marginal probabilities. Express both terms of the score
on the same product space before summing over the records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

abbrev Spins := SpinConfiguration 2

variable {A B U V : Finset Site} {F G : Pair} {μ : Spatial.Law}
    {u : BondState A} {v : BondState B}

def point (u : BondState A) (v : BondState B) (F : Pair) (p : Spins × Spins) :=
  kernel u p.1 * kernel v p.2 * F p.1 p.2

theorem continuous_point (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) : Continuous (point u v F) :=
  (((continuous_kernel u).comp continuous_fst).mul
    ((continuous_kernel v).comp continuous_snd)).mul hf

theorem int_point (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    Integrable (point u v F) (μ.toMeasure.prod μ.toMeasure) :=
  (continuous_point u v hf).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem separate_point (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    separate μ u v F = ∫ p, point u v F p ∂μ.toMeasure.prod μ.toMeasure :=
  (integral_prod _ (int_point μ u v hf)).symm

theorem int_coupled (μ : Spatial.Law) (u : BondState A) (v : BondState B)
    (hf : Continuous F.uncurry) :
    Integrable (fun σ => kernel u σ * kernel v σ * F σ σ) μ.toMeasure :=
  by
    have hd : Continuous (fun σ : Spins => F σ σ) :=
      hf.comp (show Continuous (fun σ : Spins => (σ,σ)) from continuous_id.prodMk continuous_id)
    exact Spatial.integrable μ (((continuous_kernel u).mul (continuous_kernel v)).mul hd)

theorem separate_one (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    separate μ u v (fun _ _ => 1) = Band.weight μ u * Band.weight μ v := by
  simp only [separate,mul_one,integral_const_mul,integral_mul_const,Band.weight]

theorem coupled_bound (h : Test U V F) (hf : ∀ σ τ, F σ τ ≤ 1)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    coupled μ u v F ≤ coupled μ u v (fun _ _ => 1) := by
  refine integral_mono (int_coupled μ u v h.continuous)
    (int_coupled μ u v (F := fun _ _ => 1) continuous_const) fun σ => ?_
  exact mul_le_mul_of_nonneg_left (hf σ σ) (mul_nonneg (kernel_nonneg ..) (kernel_nonneg ..))

theorem separate_bound (h : Test U V G) (hg : ∀ σ τ, G σ τ ≤ 1)
    (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    separate μ u v G ≤ separate μ u v (fun _ _ => 1) := by
  rw [separate_point μ u v h.continuous,
    separate_point μ u v (F := fun _ _ => 1) continuous_const]
  refine integral_mono (int_point μ u v h.continuous)
    (int_point μ u v (F := fun _ _ => 1) continuous_const) fun p => ?_
  exact mul_le_mul_of_nonneg_left (hg p.1 p.2) (mul_nonneg (kernel_nonneg ..) (kernel_nonneg ..))

theorem Witness.crude (h : Witness U V F G)
    (hm : coupled μ u v (fun _ _ => 1) ≤ 2 * separate μ u v (fun _ _ => 1)) :
    coupled μ u v F + separate μ u v G ≤ 3 * (Band.weight μ u * Band.weight μ v) := by
  refine (add_le_add ((coupled_bound h.slope h.slope_le μ u v).trans hm)
    (separate_bound h.intercept h.intercept_le μ u v)).trans_eq ?_
  rw [separate_one]
  ring

theorem split_slope (h : Test U V F) (μ : Spatial.Law) (u : BondState A) (v : BondState B) :
    coupled μ u v F = coupled μ u v (high F) - coupled μ u v (low F) := by
  rw [coupled,coupled,coupled,← integral_sub (int_coupled μ u v (high_test h).continuous)
    (int_coupled μ u v (low_test h).continuous)]
  exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [← mul_sub,high_sub_low])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
