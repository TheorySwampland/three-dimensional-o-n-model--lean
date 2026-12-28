module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique

/-! Euclidean invariance of labelled Schwinger moments determines the law
on the strong dual. Exponential integrability is used only on compact tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity

open Critical Critical.Interaction FirstZero MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointDistribution)
open Critical.Rotation (moment_product productTest_apply)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (b : Point 2)

include hQ in
theorem rigid_word (hw : Reconstructs μ M W) {k : ℕ} (l : Fin k → Fin 2)
    (u v : Fin k → RealTest) (hv : ∀ i x, v i x = u i (Q.mulVec x + b)) :
    Ball.RealWord μ l v = Ball.RealWord μ l u := by
  apply Complex.ofReal_injective
  unfold Ball.RealWord
  rw [← moment_product hw.1 l v, ← moment_product hw.1 l u]
  apply hw.2.1.euclidean _ _ Q b hQ
  intro x
  simp only [productTest_apply, hv]

/-- The same orthogonal motion and translation act on all spin coordinates. -/
theorem rigid_law (hm : RegularLaw μ) (hw : Reconstructs μ M W) :
    μ.map (fun ω => ω.comp (rigid Q hQ b)) = μ := by
  have ht : Continuous (fun ω : Field 2 => ω.comp (rigid Q hQ b)) :=
    ((rigid Q hQ b).precomp ℝ).continuous
  refine Identify.law_eq ?_ ?_ (Identify.integrable_eval hm)
  · intro f _ k
    have hc : Continuous (fun ω : Field 2 => (ω f) ^ k) := (continuous_eval_const f).pow _
    rw [ProbabilityMeasure.toMeasure_map, integral_map ht.measurable.aemeasurable
      hc.aestronglyMeasurable]
    apply Vector.power_eq hm (rigid Q hQ b f) f k
    intro l
    apply rigid_word Q hQ b hw
    intro i x
    exact congrArg (fun v : SpinSpace 2 => v (l i)) (rigid_apply Q hQ b f x)
  · intro f hf t
    have hc : Continuous (fun ω : Field 2 => Real.exp |t * ω f|) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_eval_const f)).abs
    rw [ProbabilityMeasure.toMeasure_map,
      integrable_map_measure hc.aestronglyMeasurable ht.measurable.aemeasurable]
    exact Identify.integrable_eval hm _ (rigid_compact Q hQ b hf) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity
