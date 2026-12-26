module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Scan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Signal

/-! Reflect the difference angle at π/4, exchanging the two lists of
Cartesian insertions. At residual radii the two probes sum to twice the
loss, so the constant part of the reward must move with the radii. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Endpoint.Fold (law first second cost energy)
open Endpoint.Fold.Step (insert)

variable {I E : Type}

open Endpoint.Fold.Base (quarter)

private def interchange (z : Sample I) : Sample I :=
  (z.1, fun i => quarter * (z.2 i)⁻¹)

private theorem interchange_preserving [Fintype I] :
    MeasurePreserving interchange (law I) (law I) := by
  have hi : MeasurePreserving (fun w : Circle => w⁻¹) uniform uniform :=
    MonoidHom.measurePreserving (f := invMonoidHom (α := Circle))
      continuous_inv (Function.Involutive.surjective inv_inv) rfl
  have ht : MeasurePreserving (fun z i => quarter * (z i)⁻¹) (product I) (product I) :=
    measurePreserving_pi _ _ (f := fun _ w => quarter * w⁻¹)
      (fun _ => (measurePreserving_mul_left uniform _).comp hi)
  exact (MeasurePreserving.id (product I)).prod ht

private theorem first_interchange (r : I → ℝ) (z : Sample I) :
    first r (interchange z) = second r z := by
  funext i
  change r i * (Complex.I * (((z.2 i)⁻¹ : Circle) : ℂ)).re = r i * (z.2 i : ℂ).im
  rw [Circle.coe_inv_eq_conj, Complex.I_mul_re, Complex.conj_im, neg_neg]

private theorem second_interchange (r : I → ℝ) (z : Sample I) :
    second r (interchange z) = first r z := by
  funext i
  change r i * (Complex.I * (((z.2 i)⁻¹ : Circle) : ℂ)).im = r i * (z.2 i : ℂ).re
  rw [Circle.coe_inv_eq_conj, Complex.I_mul_im, Complex.conj_re]

private theorem energy_swap [Fintype E] (g : Graph I E) (u : I → Circle) (x y : I → ℝ) :
    energy g u x y = energy g u y x := by
  unfold energy
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_comm]

variable [Fintype I]

private theorem probe_sum (w r : I → ℝ) (z : Sample I) :
    probe w z.1 (first r z) + probe w z.1 (second r z) = 2 * loss w r := by
  rw [probe, probe, loss, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : re (z.2 i) * re (z.2 i) + im (z.2 i) * im (z.2 i) = 1 := by
    rw [re, im, ← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  unfold first second
  linear_combination (-2 * w i * r i ^ 2) * h

/-- At full radius the correction vanishes and the sign simply reverses. -/
theorem scan_swap [Fintype E] (g : Graph I E) (w : I → ℝ) (K ε : ℝ)
    (r : I → ℝ) (p : XY.Charge I) (X Y : List I) :
    scan g (reward w K ε X) r p Y =
      scan g (reward w (K - ε * (2 * loss w r)) (-ε) Y) r p X := by
  let F (z : Sample I) :=
    insert g 1 0 p Y z.1 (first r z) (second r z) * reward w K ε X z.1 (second r z)
  have hF : Continuous F := continuous_scan g (Smooth.reward w K ε X).continuous r p Y
  have ht : (∫ z, F (interchange z) ∂law I) = ∫ z, F z ∂law I := by
    rw [← integral_map interchange_preserving.aemeasurable hF.aestronglyMeasurable,
      interchange_preserving.map_eq]
  refine ht.symm.trans (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only [F, Endpoint.Fold.Step.insert, cost, reward]
  rw [first_interchange, second_interchange, show (interchange z).1 = z.1 from rfl,
    energy_swap g z.1 (second r z) (first r z), eq_sub_of_add_eq (probe_sum w r z)]
  simp only [zero_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
end
