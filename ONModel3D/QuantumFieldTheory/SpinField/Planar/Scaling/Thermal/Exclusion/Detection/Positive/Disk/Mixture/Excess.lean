module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Component

/-! For a large posterior on the inner square, its contribution
under the true law is controlled by the excess of the unconditioned
report over a scalar envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

namespace Report

variable (A : Report) (t : ℝ)

def excess := ∫ σ, max (A.value σ - t) 0 ∂vacuum

theorem excess_nonneg : 0 ≤ A.excess t := integral_nonneg fun _ => le_max_right ..

theorem excess_integrable :
    Integrable (fun σ => max (A.value σ - t) 0) vacuum :=
  (A.integrable.sub (integrable_const t)).sup (integrable_const 0)

theorem excess_le {f : Angle → ℝ} (hf : Integrable f vacuum)
    (ht : ∀ᵐ σ ∂vacuum, f σ ≤ t) :
    A.excess t ≤ ∫ σ, |A.value σ - f σ| ∂vacuum := by
  refine integral_mono_ae (A.excess_integrable t) (A.integrable.sub hf).abs ?_
  filter_upwards [ht] with σ hσ
  exact max_le ((sub_le_sub_left hσ _).trans (le_abs_self _)) (abs_nonneg _)

def large (h : ℕ) : Set Angle := {σ | 2*t < A.posterior (square h) σ}

theorem large_observed (h : ℕ) :
    MeasurableSet[observed 2 (square h)] (A.large t h) :=
  measurableSet_lt measurable_const (A.measured _)

theorem large_plane (h : ℕ) :
    MeasurableSet[observed 2 (plane 0)] (A.large t h) :=
  CenterPlane.observed_mono (show (square h : Set Site) ⊆ plane 0 from
    fun _ hx => (Finset.mem_filter.mp hx).2) _ (A.large_observed t h)

theorem large_mass (h : ℕ) :
    (∫ σ in A.large t h, A.value σ ∂vacuum) ≤ 2 * A.excess t := by
  let s := A.large t h
  have hs := A.large_observed t h
  have hs' := hs.1
  have he : (∫ σ in s, A.posterior (square h) σ ∂vacuum) =
      ∫ σ in s, A.value σ ∂vacuum :=
    setIntegral_condExp (observed_le _ _) A.integrable hs
  have hi : Integrable (A.posterior (square h)) vacuum := integrable_condExp
  have ha : (∫ σ in s, A.posterior (square h) σ ∂vacuum) ≤
      2 * ∫ σ in s, A.posterior (square h) σ - t ∂vacuum := by
    rw [← integral_const_mul]
    refine integral_mono_ae hi.restrict ((hi.sub (integrable_const t)).restrict.const_mul 2) ?_
    filter_upwards [ae_restrict_mem hs'] with σ hσ
    have ht : 2*t < A.posterior (square h) σ := hσ
    change A.posterior (square h) σ ≤ 2 * (A.posterior (square h) σ - t)
    linarith only [ht]
  rw [integral_sub hi.restrict (integrable_const _),he,
    ← integral_sub A.integrable.restrict (integrable_const _)] at ha
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (integral_mono (A.integrable.sub (integrable_const t)).restrict
    (A.excess_integrable t).restrict (fun _ => le_max_left ..)).trans ?_
  exact setIntegral_le_integral (A.excess_integrable t) (.of_forall fun _ => le_max_right ..)

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
