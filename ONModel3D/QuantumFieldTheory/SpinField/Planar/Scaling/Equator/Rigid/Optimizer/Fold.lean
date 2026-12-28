module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Weight
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the even sum before integration. This cancels the lower-edge
tangent identically and gives an integrable majorant for the optimized
logarithm, including when the limiting norm vanishes at the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real MeasureTheory Filter Set

def folded (f : ℝ → ℝ) (u : ℝ) := baseWeight u / u^2 * (f u + f (-u))

def totalCost (f g : ℝ → ℝ) :=
  (∫ u in Ioo (0 : ℝ) 1, folded f u) + ∫ r in Ioo (0 : ℝ) 1, g r

variable {f g F R : ℝ → ℝ} {c b : ℝ}

theorem integrable_diameter_sum (hi : IntegrableOn f (Ioo (-1) 1)) :
    IntegrableOn (fun u => f u + f (-u)) (Ioo 0 1) := by
  have hj := (integrable_indicator_iff measurableSet_Ioo).mpr hi
  have hn := volume.measurePreserving_neg.integrable_comp_of_integrable hj
  have hl : IntegrableOn (fun u => f (-u)) (Ioo 0 1) := by
    refine hn.integrableOn.congr_fun ?_ measurableSet_Ioo
    intro u hu
    exact indicator_of_mem (show -u ∈ Ioo (-1 : ℝ) 1 from
      ⟨neg_lt_neg hu.2, (neg_neg_of_pos hu.1).trans zero_lt_one⟩) _
  exact (hi.mono_set (Ioo_subset_Ioo_left (by norm_num))).add hl

theorem integrable_flat (hi : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun u => (baseWeight u / u^2) * f (flat u)) (Ioo 0 1) := by
  rw [← flat_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (flat_deriv hu.1).hasDerivWithinAt) flat_inj] at hi
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro u hu
  have hb : 0 ≤ baseWeight u := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ hu.1.le hu.2.le)) (by norm_num)
  dsimp only
  rw [abs_neg, abs_of_nonneg (div_nonneg hb (sq_nonneg _)), smul_eq_mul]

private theorem symmetry (hf : ∀ u : ℝ, f u = b * u + u^2 * R u) :
    EqOn (folded f) (fun u => baseWeight u * R u + baseWeight (-u) * R (-u)) (Ioo 0 1) := by
  intro u hu
  have hn := hu.1.ne'
  rw [folded, hf, hf]
  dsimp only [baseWeight]
  field_simp
  ring

theorem integrable_folded (h : ContinuousOn R (Icc (-1) 1))
    (hf : ∀ u : ℝ, f u = b * u + u^2 * R u) :
    IntegrableOn (folded f) (Ioo 0 1) := by
  have hr : IntegrableOn (fun u => baseWeight u * R u) (Ioo (-1) 1) :=
    ((baseWeight_continuous.continuousOn.mul h).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  exact (integrable_diameter_sum hr).congr_fun (symmetry hf).symm measurableSet_Ioo

theorem totalCost_eq (h : ContinuousOn R (Icc (-1) 1))
    (hf : ∀ u : ℝ, f u = b * u + u^2 * R u) (g : ℝ → ℝ) : totalCost f g = cost R g := by
  have hr : IntegrableOn (fun u => baseWeight u * R u) (Ioo (-1) 1) :=
    ((baseWeight_continuous.continuousOn.mul h).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  rw [totalCost, cost, diameter_sum hr, setIntegral_congr_fun measurableSet_Ioo (symmetry hf)]

theorem diameter_price (h : Density F) (s : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (folded (log ∘ diameterNorm F s c)) (Ioo 0 1) ∧
    (∫ u in Ioo (0 : ℝ) 1, folded (log ∘ diameterNorm F s c) u) =
      8 * (∫ u in Ioo (-1 : ℝ) 1, taperBase u) + ∫ y in Ioi (0 : ℝ), doubleMode F s c y := by
  have hv := integrable_flat (double_mode_integrable h s (Ioo_subset_Icc_self hc))
  have ht := (integrable_diameter_sum taper_base_integrable).const_mul 8
  have he : EqOn (folded (log ∘ diameterNorm F s c))
      (fun u => 8 * (taperBase u + taperBase (-u)) +
        baseWeight u / u^2 * doubleMode F s c (flat u)) (Ioo 0 1) := by
    intro u hu
    have hp : u ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num) hu
    have hn : -u ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hu.2, (neg_neg_of_pos hu.1).trans zero_lt_one⟩
    rw [folded, Function.comp_apply, Function.comp_apply, diameter_log _ _ _ hp, diameter_log _ _ _ hn,
      bottom_flat hc hp hu.1.ne', bottom_flat hc hn (neg_ne_zero.mpr hu.1.ne'),
      flat_reflect hu.1.ne']
    simp only [taperBase, baseWeight, neg_sq, doubleMode]
    ring
  refine ⟨(ht.add hv).congr ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => (he hr).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add ht hv, integral_const_mul,
    diameter_sum taper_base_integrable, flat_integral]

theorem arc_price (h : Density F) (s c : ℝ) :
    IntegrableOn (log ∘ arcNorm F s c) (Ioo 0 1) ∧
    (∫ r in Ioo (0 : ℝ) 1, log (arcNorm F s c r)) =
      8 * (∫ r in Ioo (0 : ℝ) 1, taperArc r) + ∫ r in Ioo (0 : ℝ) 1, upperMode F s c r := by
  have he : (fun r => log (arcNorm F s c r)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun r => 8 * taperArc r + upperMode F s c r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume c)]
      with r hr hn using arc_log F s hr hn
  have h₁ := taper_arc_integrable.const_mul 8
  have h₂ := upper_mode_integrable h s c
  refine ⟨(h₁.add h₂).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h₁ h₂, integral_const_mul]

theorem logarithmic_price (h : Density F) (s : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) :
    totalCost (log ∘ diameterNorm F s c) (log ∘ arcNorm F s c) = bias F s c := by
  rw [totalCost, (diameter_price h s hc).2]
  simp only [Function.comp_apply]
  rw [(arc_price h s c).2, ← mode_balance h s (Ioo_subset_Icc_self hc)]
  linarith only [taper_balanced]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
