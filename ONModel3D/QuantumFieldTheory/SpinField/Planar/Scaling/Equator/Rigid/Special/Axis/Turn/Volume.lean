module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The boost and the wedge reflection preserve spacetime Lebesgue measure. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open MeasureTheory Real Matrix
open scoped Matrix

private def entries : Event ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2 0, p.2 1]
  invFun v := (v 0, WithLp.toLp 2 ![v 1, v 2])
  left_inv p := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' c p := by
    funext i
    fin_cases i <;> rfl

private def lorentzMatrix (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cosh s, sinh s, 0; sinh s, cosh s, 0; 0, 0, 1]

private theorem lorentz_matrix (s : ℝ) :
    entries.toLinearMap.comp ((lorentz s).toLinearEquiv.toLinearMap.comp entries.symm.toLinearMap) =
      Matrix.toLin' (lorentzMatrix s) := by
  apply LinearMap.ext
  intro x
  funext i
  let p : Event := (x 0, WithLp.toLp 2 ![x 1, x 2])
  change entries (lorentz s p) i = ((lorentzMatrix s) *ᵥ x) i
  fin_cases i
  · change (lorentz s p).1 = ((lorentzMatrix s) *ᵥ x) 0
    rw [lorentz_time]
    simp [lorentzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p]
  · change (lorentz s p).2 0 = ((lorentzMatrix s) *ᵥ x) 1
    rw [lorentz_longitudinal]
    simp [lorentzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p, add_comm]
  · change (lorentz s p).2 1 = ((lorentzMatrix s) *ᵥ x) 2
    rw [lorentz_transverse]
    simp [lorentzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p]

private def flipMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

private theorem flip_matrix :
    entries.toLinearMap.comp (flip.toLinearEquiv.toLinearMap.comp entries.symm.toLinearMap) =
      Matrix.toLin' flipMatrix := by
  apply LinearMap.ext
  intro x
  funext i
  let p : Event := (x 0, WithLp.toLp 2 ![x 1, x 2])
  change entries (flip p) i = (flipMatrix *ᵥ x) i
  fin_cases i
  · change (flip p).1 = (flipMatrix *ᵥ x) 0
    simp [flipMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p]
  · change (flip p).2 0 = (flipMatrix *ᵥ x) 1
    simp [flipMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p]
  · change (flip p).2 1 = (flipMatrix *ᵥ x) 2
    simp [flipMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p]

private theorem preserving_of_det_one (e : Event ≃L[ℝ] Event)
    (he : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    MeasurePreserving e volume volume := by
  have : Measure.IsAddHaarMeasure (volume : Measure ℝ) := by
    rw [← addHaarMeasure_eq_volume]
    infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]
    infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure Event) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    infer_instance
  refine ⟨e.continuous.measurable, ?_⟩
  change Measure.map e.toLinearEquiv.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [he]; exact one_ne_zero),
    he, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

theorem lorentz_preserving (s : ℝ) : MeasurePreserving (lorentz s) volume volume := by
  apply preserving_of_det_one
  rw [← LinearMap.det_conj _ entries, lorentz_matrix, LinearMap.det_toLin', Matrix.det_fin_three]
  simpa [lorentzMatrix, pow_two] using cosh_sq_sub_sinh_sq s

theorem flip_preserving : MeasurePreserving flip volume volume := by
  apply preserving_of_det_one
  rw [← LinearMap.det_conj _ entries, flip_matrix, LinearMap.det_toLin', Matrix.det_fin_three]
  norm_num [flipMatrix]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
