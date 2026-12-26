module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean.Single
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! On two copies the independent sampling laws give the product of
the two graph densities, with the square of the original partition
function as denominator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram

theorem finite_mean (Λ : Finset Site) {F : Sample ↥Λ → ℝ} (hF : Continuous F) :
    mean (XY.freeLaw betaChi Λ) (fun s => F (restrict Λ s)) = Replica.mean (graph Λ) F := by
  let W := XY.angleWeight (graph Λ).charge (graph Λ).coupling 1
  let H (x : ↥Λ → Circle) := ∫ y, F (x,y) * W y ∂XY.product ↥Λ
  let Z := Bridge.vacuum (graph Λ) 1
  let μ := (XY.freeLaw betaChi Λ).toMeasure
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hc : Continuous H := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product ↥Λ)
        (f := fun x y => F (x,y) * W y) (hF.mul (hw.comp continuous_snd)) isCompact_univ
  have hi : Integrable (fun s => F (restrict Λ (angles s))) (μ.prod μ) :=
    ((hF.comp (continuous_restrict Λ)).comp continuous_angles).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      (∫ τ, F (restrict Λ (angles (σ,τ))) ∂μ) = H (localAngles Λ σ) / Z :=
    finite_single Λ (F := fun y => F (localAngles Λ σ,y))
      (hF.comp (continuous_const.prodMk continuous_id))
  rw [mean,integral_prod _ hi,Replica.mean_eq,integral_prod _ (integrable_weighted (graph Λ) hF)]
  simp_rw [he]
  rw [integral_div,finite_single Λ hc,← div_mul_eq_div_div,sq]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun x => ?_))
  change H x * W x = ∫ y, F (x,y) * (W x * W y) ∂XY.product ↥Λ
  unfold H
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [mul_assoc,mul_comm (W y)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
