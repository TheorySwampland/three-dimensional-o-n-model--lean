module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Angle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Pair

/-! At full radius a positive folded leg is twice the first coordinate
times the common phase. Changing to common and difference angles keeps
the physical tilt and the original two vacuum denominators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels)
open Endpoint
open Endpoint.Fold (first second)
open XY (doubleAngles)

variable {I E : Type}

private theorem monomial_true (z : Sample I) (l : List I) :
    Positive.monomial z.2 (l.map (Prod.mk true)) =
      2 ^ l.length * Fold.word (first 1 z) l := by
  induction l with
  | nil => simp [Positive.monomial, Fold.word]
  | cons i l ih =>
    change 2 * XY.re (z.2 i) * Positive.monomial z.2 (l.map (Prod.mk true)) =
      2 ^ (l.length + 1) * (first 1 z i * Fold.word (first 1 z) l)
    rw [ih, first, Pi.one_apply, one_mul, pow_succ]
    ring

theorem positive_double (p n : List I) (z : Sample I) :
    word (folded (doubleAngles I z)) (p.map (Prod.mk true)) (n.map (Prod.mk true)) =
      2 ^ (p.length + n.length) * (XY.re ((labels p / labels n) z.1) *
        Fold.word (first 1 z) (p ++ n)) := by
  have hm (l : List I) : (l.map (Prod.mk true)).map Prod.snd = l := by
    simp [Function.comp_def]
  rw [Positive.word_double, hm p, hm n, ← List.map_append]
  change XY.re ((labels p / labels n) z.1) * Positive.monomial z.2 ((p ++ n).map (Prod.mk true)) = _
  rw [monomial_true, List.length_append, mul_left_comm]

variable [Fintype E] (g : Graph I E)

theorem weight_energy (z : Sample I) :
    weight g (doubleAngles I z) = Real.exp (Fold.energy g z.1 (first 1 z) (second 1 z)) := by
  change XY.angleWeight g.charge g.coupling 1 (z.1 / z.2) *
    XY.angleWeight g.charge g.coupling 1 (z.1 * z.2) = _
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add,
    ← Finset.sum_add_distrib, Fold.Base.energy_eq]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  have he := XY.real_add_pair (g.charge e z.1) (g.charge e z.2) 1
  simp only [mul_one] at he
  rw [map_div, map_mul, Pi.one_apply, mul_one, mul_one, ← mul_add, he]
  simp only [Pi.one_apply, one_mul]
  ring

variable [Fintype I]

theorem angle_block (v : I → ℝ) (p n : List I) (F : Sample I → ℝ) (P : Test I)
    (hF : Continuous F) (hP : ∀ z, F (doubleAngles I z) = P z.1 (second 1 z)) :
    block g v p n F = 2 ^ (p.length + n.length) / vacuum g 1 ^ 2 *
      angle g v (labels p / labels n) (p ++ n) P := by
  let H (s : Sample I) :=
    word (folded s) (p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s * F s * weight g s
  have hc : Continuous H := (((continuous_word continuous_folded _ _).mul
    (continuous_tilt v)).mul hF).mul (continuous_weight g)
  have hp := XY.doubleAngles_preserving I
  have he : (∫ s, H s ∂(XY.product I).prod (XY.product I)) =
      ∫ z, H (doubleAngles I z) ∂Fold.law I := by
    exact (congrArg (fun μ => ∫ s, H s ∂μ) hp.map_eq.symm).trans
      (integral_map hp.aemeasurable hc.aestronglyMeasurable)
  rw [block, mean_eq, he, angle, div_mul_eq_mul_div, ← integral_const_mul]
  refine congrArg (· / vacuum g 1 ^ 2) (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  simp only [H, positive_double, hP, weight_energy, Fold.Step.insert, Fold.cost,
    zero_apply, add_zero, one_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
