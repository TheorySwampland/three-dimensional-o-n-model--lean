module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial

/-! The record comparison in `flux/weaken.md`. On a missing-sign event
the predicted value of the surviving wall is the same before and after
one cut. The density comparison is needed only for the retained record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory
open scoped ENNReal

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A shared prediction on the event `E`, tested against every nonnegative
measurable function of the record. The record laws on `E` are unnormalized. -/
structure Record (Y : Type*) [MeasurableSpace Y] (μ ν : Measure Ω) (E : Set Ω)
    (W : Ω → ℝ≥0∞) (C : ℝ) where
  view : Ω → Y
  measurable : Measurable view
  predict : Y → ℝ≥0∞
  predicted : Measurable predict
  source : ∀ f : Y → ℝ≥0∞, Measurable f →
    (∫⁻ ω in E, f (view ω) * W ω ∂μ) = ∫⁻ ω in E, f (view ω) * predict (view ω) ∂μ
  target : ∀ f : Y → ℝ≥0∞, Measurable f →
    (∫⁻ ω in E, f (view ω) * W ω ∂ν) = ∫⁻ ω in E, f (view ω) * predict (view ω) ∂ν
  density : (μ.restrict E).map view ≤ ENNReal.ofReal C • (ν.restrict E).map view

namespace Record

variable {μ ν : Measure Ω} {E : Set Ω} {W : Ω → ℝ≥0∞} {C : ℝ}

/-- When the wall weights are part of the record, only its density
comparison is needed. This applies to the two separated endpoint bands. -/
def observed (view : Ω → Y) (hv : Measurable view) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (h : W = g ∘ view)
    (hd : (μ.restrict E).map view ≤ ENNReal.ofReal C • (ν.restrict E).map view) :
    Record Y μ ν E W C where
  view := view
  measurable := hv
  predict := g
  predicted := hg
  source _ _ := by rw [h]; rfl
  target _ _ := by rw [h]; rfl
  density := hd

theorem compare (r : Record Y μ ν E W C) :
    (∫⁻ ω in E, W ω ∂μ) ≤ ENNReal.ofReal C * ∫⁻ ω in E, W ω ∂ν := by
  have h := lintegral_mono' r.density (le_refl r.predict)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map r.predicted r.measurable,
    lintegral_map r.predicted r.measurable] at h
  have hs := r.source (fun _ => 1) measurable_const
  have ht := r.target (fun _ => 1) measurable_const
  simp only [one_mul] at hs ht
  rwa [hs, ht]

end Record

namespace Trial

variable (a : Trial Ω) (spin : Ω → SpinConfiguration 2)

/-- One nonnegative wall weight, in the range used by `withDensity`. -/
def fee (e : Bool) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (a.wall e (spin ω))

theorem tilt_eq (P : ProbabilityMeasure Ω) (e : Bool)
    (hf : ∀ i, Measurable (a.fee spin i)) :
    a.tilt spin P = (P.toMeasure.withDensity (a.fee spin (!e))).withDensity (a.fee spin e) := by
  rw [← withDensity_mul _ (hf _) (hf _), tilt]
  congr 1
  funext ω
  rw [ENNReal.ofReal_mul (a.nonneg _ _), Pi.mul_apply]
  cases e
  · exact mul_comm _ _
  · rfl

/-- On a missing-sign event cut away the opposite wall. The first record
retains the surviving wall. On the second, conditioning across the band
gives the same prediction in the cut and uncut laws. -/
theorem missing_of_record (P Q : ProbabilityMeasure Ω) (k : Bool × Bool) (e : Bool)
    (hf : ∀ i, Measurable (a.fee spin i)) (hE : MeasurableSet (a.miss k))
    (hi : Integrable (fun ω => a.wall e (spin ω)) P.toMeasure)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (cut : Record X (P.toMeasure.withDensity (a.fee spin (!e))) Q.toMeasure
      (a.miss k) (a.fee spin e) A)
    (prediction : Record Y Q.toMeasure P.toMeasure (a.miss k) (a.fee spin e) D) :
    (a.tilt spin P).real (a.miss k) ≤ A * D * a.read spin P e := by
  have he : (∫⁻ ω, a.fee spin e ω ∂P.toMeasure) = ENNReal.ofReal (a.read spin P e) :=
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => a.nonneg e (spin ω))).symm
  have hn : 0 ≤ a.read spin P e := integral_nonneg fun ω => a.nonneg e (spin ω)
  have h : a.tilt spin P (a.miss k) ≤ ENNReal.ofReal (A * D * a.read spin P e) := by
    rw [a.tilt_eq spin P e hf, withDensity_apply _ hE, ENNReal.ofReal_mul (mul_nonneg hA hD),
      ENNReal.ofReal_mul hA, mul_assoc, ← he]
    exact cut.compare.trans (mul_le_mul_right prediction.compare _ |>.trans
      (mul_le_mul_right (mul_le_mul_right (setLIntegral_le_lintegral _ _) _) _))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hA hD) hn))

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
