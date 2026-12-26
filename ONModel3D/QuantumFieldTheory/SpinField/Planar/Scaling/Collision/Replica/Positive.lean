module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Angle

/-! Folded positivity for the signed vertical fields of
`xy-cft/endpoint/degree.md` and `xy-cft/endpoint/signed.md`. After the
Haar change of variables the vertical weight depends only on the overlap,
so its coefficients need no sign constraint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian.Bridge Replica.Positive
open Arm (labels)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

/-- Folded words have nonnegative mean against every continuous
nonnegative function of the full overlap. -/
theorem overlap_nonneg (F : (I → ℝ) → ℝ) (hF : Continuous F) (h₀ : ∀ q, 0 ≤ F q)
    (p n : List (Bool × I)) :
    0 ≤ mean g (fun s => word (folded s) p n * F (overlap s)) := by
  let A (s : Sample I) := word (folded s) p n * F (overlap s) * weight g s
  have hA : Continuous A :=
    ((continuous_word continuous_folded p n).mul
      (hF.comp (continuous_pi continuous_overlap))).mul (continuous_weight g)
  let ρ := (XY.product I).prod (XY.product I)
  have hp := XY.doubleAngles_preserving I
  have he : (∫ z, A (XY.doubleAngles I z) ∂ρ) = ∫ z, A z ∂ρ := by
    rw [← integral_map hp.aemeasurable hA.aestronglyMeasurable,hp.map_eq]
  refine div_nonneg ?_ (sq_nonneg _)
  change 0 ≤ ∫ z, A z ∂ρ
  rw [← he]
  refine (exp_nonneg F hF h₀ (fun d : E × Bool => g.coupling d.1 / 2)
    (fun d => div_nonneg (g.nonneg d.1) zero_le_two) (fun d => g.charge d.1) (ends g)
    (labels (p.map Prod.snd) / labels (n.map Prod.snd)) (p ++ n)).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with z
  unfold A
  rw [word_double,overlap_double,weight_double]

/-- No condition on the sign of the vertical field. -/
theorem observed_nonneg (v : I → ℝ) (p n : List (Bool × I)) :
    0 ≤ observed g v p n :=
  overlap_nonneg g (fun q => Real.exp (∑ i, v i * q i))
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).rexp
    (fun _ => (Real.exp_pos _).le) p n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
