module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Average
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pull back one common bill on the curvature square by the two
chamber maps. The upper distortion estimate transports both the
null exceptions and the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Filter MeasureTheory Biarc
open Strong.Hinge (Average zone)
open scoped ENNReal

def row (β : ℝ → ℝ) (p : ℝ × ℝ) := β p.1 + β p.2

variable {B l t w : ℝ} {β : ℝ → ℝ} {P : ℝ → ℝ → Prop}

local notation "μ" => (volume.restrict zone)
local notation "ν" => (volume.restrict launch)

theorem box_prod : volume.restrict Biarc.box = ((μ).prod μ) := by
  rw [Measure.volume_eq_prod,Measure.prod_restrict]
  rfl

theorem box_ae (h : ∀ᵐ a : ℝ, a ∈ zone → P a (β a)) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict Biarc.box, P p.1 (β p.1) ∧ P p.2 (β p.2) := by
  have hh : ∀ᵐ a : ℝ ∂μ, P a (β a) := by
    filter_upwards [h.filter_mono ae_restrict_le,ae_restrict_mem (show MeasurableSet zone from measurableSet_Icc)]
      with a hi hz using hi hz
  rw [box_prod]
  exact (Measure.quasiMeasurePreserving_fst.ae hh).and
    (Measure.quasiMeasurePreserving_snd.ae hh)

theorem row_measurable (hm : Measurable β) : Measurable (row β) :=
  (hm.comp measurable_fst).add (hm.comp measurable_snd)

theorem box_price (hm : Measurable β) (hi : Integrable β) (hn : ∀ a, 0 ≤ β a)
    (hB : 0 ≤ B) (hu : (∫ a, β a) ≤ B) :
    (∫⁻ p in Biarc.box, ENNReal.ofReal (row β p)) ≤ ENNReal.ofReal (44*B) := by
  have hh : (∫⁻ a, ENNReal.ofReal (β a) ∂μ) ≤ ENNReal.ofReal B := by
    refine (setLIntegral_le_lintegral ..).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal hu
  let F := fun p : ℝ × ℝ => ENNReal.ofReal (β p.1)
  have hF : Measurable F := (hm.comp measurable_fst).ennreal_ofReal
  have hf : (∫⁻ p, F p ∂((μ).prod μ)) ≤ ENNReal.ofReal (22*B) := by
    rw [lintegral_prod F hF.aemeasurable]
    simp only [F,lintegral_const,Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hm.ennreal_ofReal,zone,Real.volume_Icc,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 22)]
    rw [show (11:ℝ)- -11 = 22 by norm_num,mul_comm]
    exact mul_le_mul_of_nonneg_left hh bot_le
  have he : (fun p => ENNReal.ofReal (row β p)) =
      fun p => F p + F p.swap := by
    funext p
    exact ENNReal.ofReal_add (hn _) (hn _)
  rw [box_prod,he,lintegral_add_left hF,lintegral_prod_swap F,
    show 44*B = 22*B+22*B by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hf hf

theorem bill_image (h : Duration l) (hw : w ∈ Biarc.small) (ht : t ∈ Icc 0 l)
    (hm : Measurable β) (hi : Integrable β) (hn : ∀ a, 0 ≤ β a)
    (hB : 0 ≤ B) (hu : (∫ a, β a) ≤ B)
    (ha : ∀ᵐ a : ℝ, a ∈ zone → P a (β a)) :
    AEMeasurable (fun p => row β (pair w t p)) ν ∧
      (∀ᵐ p ∂ν, P (pair w t p).1 (β (pair w t p).1) ∧
        P (pair w t p).2 (β (pair w t p).2)) ∧
      (∫⁻ p, ENNReal.ofReal (row β (pair w t p)) ∂ν) ≤ ENNReal.ofReal (176*B) := by
  have he : AEMeasurable (pair w t) ν := (h.control w hw t ht).1.continuousOn.aemeasurable compact_launch.measurableSet
  have hf := h.upper hw ht
  refine ⟨(row_measurable hm).comp_aemeasurable he,ae_of_ae_map he
    ((Measure.ae_smul_measure (box_ae ha) ((2:ℝ≥0∞)^2)).filter_mono (ae_mono hf)),?_⟩
  rw [← lintegral_map' (f := fun p => ENNReal.ofReal (row β p))
    (row_measurable hm).ennreal_ofReal.aemeasurable he]
  refine (lintegral_mono' hf le_rfl).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (box_price hm hi hn hB hu) bot_le).trans ?_
  norm_num [show 176*B = 4*(44*B) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
