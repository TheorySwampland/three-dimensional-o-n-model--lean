module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Kept

/-! An integrable exterior multiplier contributes to a redraw
event by the weighted mean of its fixed-rim probabilities. -/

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

variable {f : Angle → ℝ}

theorem transfers (hf : Measurable[observed 2 (kept S)] f)
    (hi : Integrable f vacuum) : Integrable f (redrawn S) := by
  have hm := hf.mono (observed_le _ _) le_rfl
  refine (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
    hm.aemeasurable).mp ?_
  rw [law_eq S hf]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi

theorem weighted {s : Set Angle} (hs : MeasurableSet s)
    (hf : Measurable[observed 2 (kept S)] f) (hi : Integrable f vacuum) :
    (∫ σ in s, f σ ∂redrawn S) = ∫ σ, f σ * redraw S s σ ∂vacuum := by
  let t := (overwrite S) ⁻¹' s
  let ρ := vacuum.prod (prior (Core S))
  have ht : MeasurableSet t := hs.preimage (overwrite S).continuous.measurable
  have hm := hf.mono (observed_le _ _) le_rfl
  have hp (p : Pair S) : 0 ≤ likelihood S p := sq_nonneg _
  have hρ : MeasurePreserving Prod.fst ρ vacuum := measurePreserving_fst
  have hq : Integrable (fun p : Pair S => likelihood S p * f p.1) ρ :=
    (hρ.integrable_comp_of_integrable hi).bdd_mul (likelihood S).continuous.aestronglyMeasurable
      (.of_forall (likelihood S).norm_coe_le_norm)
  rw [← integral_indicator hs,redrawn,integral_map (overwrite S).continuous.measurable.aemeasurable
    (hm.indicator hs).aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
    (likelihood S).continuous.measurable.ennreal_ofReal (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  refine Eq.trans (integral_congr_ae (g := t.indicator (fun p => likelihood S p * f p.1)) ?_) ?_
  · refine .of_forall fun p => ?_
    have he : f (overwrite S p) = f p.1 := unchanged S hf _ _
    by_cases h : overwrite S p ∈ s <;> simp [h,he,t]
  rw [integral_prod _ (hq.indicator ht)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [redraw,← integral_indicator (hs.preimage (replace S σ).continuous.measurable),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hm : replace S σ x ∈ s <;>
    simp [t,show overwrite S (σ,x) = replace S σ x from rfl,likelihood,hm,mul_comm]

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
