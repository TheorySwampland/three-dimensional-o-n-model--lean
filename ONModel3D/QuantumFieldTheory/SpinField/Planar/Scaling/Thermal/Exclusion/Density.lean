module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Record

/-! Convert the one- and two-cut density identities of `flux/weaken.md`
into event estimates. The normalization factors are those in the
weakened graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial

open MeasureTheory
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (a : Trial Ω) (spin : Ω → SpinConfiguration 2) (P Q : ProbabilityMeasure Ω)

/-- The protected endpoint record gives the pre- and post-deletion
comparison for the weighted success of the two local tests. -/
theorem deletion_of_record {D : ℝ} (hD : 0 ≤ D)
    (hf : IsFiniteMeasure (a.tilt spin Q))
    (r : Record X P.toMeasure Q.toMeasure a.good (fun ω =>
      ENNReal.ofReal (a.wall false (spin ω) * a.wall true (spin ω))) D) :
    (a.tilt spin P).real a.good ≤ D * (a.tilt spin Q).real a.good := by
  have h : a.tilt spin P a.good ≤ ENNReal.ofReal D * a.tilt spin Q a.good := by
    rw [tilt, tilt, withDensity_apply', withDensity_apply']
    exact r.compare
  simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

/-- Remove the wall at the opposite end. Its pointwise bound uses the
unnormalized cut density `v`. The identity for that density only needs
to hold on the retained side, where the other wall is observable. -/
def cutRecord (e : Bool) (E : Set Ω) (v : Ω → ℝ≥0∞)
    (view : Ω → X) (hv : Measurable view) (g : X → ℝ≥0∞) (hg : Measurable g)
    (hread : a.fee spin e = g ∘ view) {C D : ℝ} (hC : 0 ≤ C)
    (hw : a.fee spin (!e) ≤ᵐ[P.toMeasure] ENNReal.ofReal C • v)
    {Z : ℝ≥0∞} (hZ : Z ≤ ENNReal.ofReal D)
    (hcut : ((P.toMeasure.withDensity v).restrict E).map view =
      Z • (Q.toMeasure.restrict E).map view) :
    Record X (P.toMeasure.withDensity (a.fee spin (!e))) Q.toMeasure
      E (a.fee spin e) (C * D) := by
  refine Record.observed view hv g hg hread ?_
  have he := Measure.map_mono
    (Measure.restrict_mono (Set.Subset.refl E) (withDensity_mono hw)) hv
  rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_smul,
    Measure.map_smul _ hv.aemeasurable, hcut, smul_smul] at he
  refine he.trans ?_
  rw [ENNReal.ofReal_mul hC]
  intro A
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_left (mul_le_mul_right hZ _) _

/-- Both pointwise wall comparisons and the two-cut normalization are
paid only once on the event with all four signs. -/
theorem double_of_density (u v : Ω → ℝ≥0∞) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hi : a.fee spin false ≤ᵐ[P.toMeasure] ENNReal.ofReal A • v)
    (ho : a.fee spin true ≤ᵐ[P.toMeasure] ENNReal.ofReal B • u)
    {Z : ℝ≥0∞} (hZ : Z ≤ ENNReal.ofReal D)
    (hcut : (P.toMeasure.withDensity (v * u)) a.success = Z * Q.toMeasure a.success) :
    (a.tilt spin P).real a.success ≤ A * B * D * Q.toMeasure.real a.success := by
  have hdom : a.tilt spin P ≤ ENNReal.ofReal (A * B) • P.toMeasure.withDensity (v * u) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    filter_upwards [hi, ho] with ω hi' ho'
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, fee] at hi' ho' ⊢
    rw [ENNReal.ofReal_mul (a.nonneg _ _), ENNReal.ofReal_mul hA, mul_mul_mul_comm]
    exact mul_le_mul' hi' ho'
  have h : a.tilt spin P a.success ≤ ENNReal.ofReal (A * B * D) * Q.toMeasure a.success := by
    refine (hdom a.success).trans ?_
    rw [smul_apply, smul_eq_mul, hcut, ENNReal.ofReal_mul (mul_nonneg hA hB),
      mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left hZ _) _
  simpa only [Measure.real_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hA hB) hD)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial
