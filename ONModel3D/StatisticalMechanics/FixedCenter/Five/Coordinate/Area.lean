module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Box
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Change of variables between an open box and its unbounded coordinates. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℝ} {d : ι → ℝ}

private theorem abs_det (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    |(Linear.lin (Matrix.diagonal (fun i => speed b (d i) (z i)))).det| = weight b d z := by
  rw [Linear.lin_det, Matrix.det_diagonal]
  exact abs_of_pos (weight_pos hb hd z)

theorem integral_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) (F : (ι → ℝ) → ℝ) :
    (∫ w in box d, F w) = ∫ z, weight b d z * F (decode b d z) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun z _ => (hasFDerivAt_decode hb hd z).hasFDerivWithinAt) (decode_injective hb hd).injOn F
  rw [Set.image_univ, range_decode hb hd, Measure.restrict_univ] at h
  simpa only [abs_det hb hd,
    smul_eq_mul] using h

theorem lintegral_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) (F : (ι → ℝ) → ℝ≥0∞) :
    (∫⁻ w in box d, F w) = ∫⁻ z, ENNReal.ofReal (weight b d z) * F (decode b d z) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun z _ => (hasFDerivAt_decode hb hd z).hasFDerivWithinAt) (decode_injective hb hd).injOn F
  rw [Set.image_univ, range_decode hb hd, Measure.restrict_univ] at h
  simpa only [abs_det hb hd]
    using h

theorem map_decode_weight (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    (volume.withDensity (fun z => ENNReal.ofReal (weight b d z))).map (decode b d) =
      volume.restrict (box d) := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume
    MeasurableSet.univ.nullMeasurableSet
    (fun z _ => (hasFDerivAt_decode hb hd z).hasFDerivWithinAt) (decode_injective hb hd).injOn
  rw [Set.image_univ, range_decode hb hd, Measure.restrict_univ] at h
  simpa only [abs_det hb hd]
    using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
