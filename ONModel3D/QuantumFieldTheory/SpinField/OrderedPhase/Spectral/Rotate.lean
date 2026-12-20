module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
public import NonzeroQFT.EuclideanPullback
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Orthogonal change of variables for the continuum Fourier window.
Precomposing a real test by a rotation applies the same rotation to its
Fourier argument. Transferring a rotation from the density to the test
therefore uses the transpose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply)

variable (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)

include hQ in
theorem orthogonal_transpose : Q.transpose.transpose * Q.transpose = 1 := by
  rw [Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp hQ

include hQ hd in
theorem preserving_rotation :
    MeasurePreserving (fun x : Point 2 => Q.mulVec x) volume volume := by
  refine ⟨(rotationPointEquiv Q hQ).continuous.measurable,?_⟩
  have hne : Q.det ≠ 0 := by rw [hd]; exact one_ne_zero
  change Measure.map Q.mulVec volume = volume
  rw [← Matrix.coe_mulVecLin,← Matrix.toLin'_apply',
    Real.map_matrix_volume_pi_eq_smul_volume_pi hne,hd,inv_one,abs_one,
    ENNReal.ofReal_one,one_smul]

theorem compact_rotation {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(rotationRealTestCLM Q hQ f)) :=
  hf.comp_homeomorph (rotationPointEquiv Q hQ).toHomeomorph

include hQ in
theorem planeWave_rotation (q x : Point 2) :
    planeWave (Q.mulVec q) (Q.mulVec x) = planeWave q x := by
  have he : dotProduct (Q.mulVec q) (Q.mulVec x) = dotProduct q x := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hQ,
      Matrix.one_mulVec]
  unfold dotProduct at he
  rw [planeWave,planeWave,he]

include hd in
theorem windowTransform_rotation (f : RealTest) (q : Point 2) :
    windowTransform (rotationRealTestCLM Q hQ f) q = windowTransform f (Q.mulVec q) := by
  refine Eq.trans ?_ ((preserving_rotation Q hQ hd).integral_comp
    (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
    (fun x => planeWave (Q.mulVec q) x * (f x : ℂ)))
  apply integral_congr_ae
  filter_upwards with x
  rw [rotationRealTestCLM_apply,planeWave_rotation Q hQ]

include hd in
theorem integral_rotation_density (u : Point 2 → ℝ) (f : RealTest) :
    (∫ q, u (Q.mulVec q) * ‖windowTransform f q‖^2) =
      ∫ q, u q * ‖windowTransform
        (rotationRealTestCLM Q.transpose (orthogonal_transpose Q hQ) f) q‖^2 := by
  have ht : Q.transpose.det = 1 := by rw [Matrix.det_transpose,hd]
  have he := (preserving_rotation Q hQ hd).integral_comp
    (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
    (fun q => u q * ‖windowTransform f (Q.transpose.mulVec q)‖^2)
  simpa only [windowTransform_rotation Q.transpose (orthogonal_transpose Q hQ) ht,
    Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec] using he

include hd in
theorem integrable_rotation_density_iff (u : Point 2 → ℝ) (f : RealTest) :
    Integrable (fun q => u (Q.mulVec q) * ‖windowTransform f q‖^2) ↔
      Integrable (fun q => u q * ‖windowTransform
        (rotationRealTestCLM Q.transpose (orthogonal_transpose Q hQ) f) q‖^2) := by
  have ht : Q.transpose.det = 1 := by rw [Matrix.det_transpose,hd]
  have he := (preserving_rotation Q hQ hd).integrable_comp_emb
    (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
    (g := fun q => u q * ‖windowTransform f (Q.transpose.mulVec q)‖^2)
  simpa only [Function.comp_def,windowTransform_rotation Q.transpose (orthogonal_transpose Q hQ) ht,
    Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
