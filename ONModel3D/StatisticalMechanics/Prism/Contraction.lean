module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith

/-! The contraction in prism/bridge.md, lines 3–12 and 19–36.
Apply positivity to the difference of the two tests and use symmetry
to identify the two marginal integrals. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory Filter

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Q : Measure (X × X)} [IsFiniteMeasure Q]

private theorem integrable_pair (f g : C(X, ℝ)) :
    Integrable (fun z => f z.1 * g z.2) Q := by
  refine Integrable.of_bound
    (((f.continuous.measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable)
    (‖f‖ * ‖g‖) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

private theorem integral_dist_sq (Q : Measure (X × X)) [IsFiniteMeasure Q] (f g : C(X, ℝ)) :
    (∫ z, (f z.1 - g z.2)^2 ∂Q) =
      (∫ z, f z.1 ^ 2 ∂Q) - 2 * (∫ z, f z.1 * g z.2 ∂Q) + ∫ z, g z.2 ^ 2 ∂Q := by
  have hf : Integrable (fun z => f z.1 ^ 2) Q := by
    simpa only [sq, ContinuousMap.mul_apply, ContinuousMap.one_apply, mul_one] using
      integrable_pair (Q := Q) (f * f) 1
  have hg : Integrable (fun z => g z.2 ^ 2) Q := by
    simpa only [sq, ContinuousMap.mul_apply, ContinuousMap.one_apply, one_mul] using
      integrable_pair (Q := Q) 1 (g * g)
  have hfg := (integrable_pair (Q := Q) f g).const_mul (2 : ℝ)
  simp_rw [sub_sq, mul_assoc]
  rw [integral_add (hf.sub' hfg) hg, integral_sub hf hfg, integral_const_mul]

theorem contraction
    (hs : ∀ F G : C(X, ℝ), (∫ z, F z.1 * G z.2 ∂Q) = ∫ z, G z.1 * F z.2 ∂Q)
    (hp : ∀ F : C(X, ℝ), 0 ≤ ∫ z, F z.1 * F z.2 ∂Q) (f g : C(X, ℝ)) :
    (∫ z, f z.1 ^ 2 ∂Q) - (∫ z, f z.1 * f z.2 ∂Q) ≤ ∫ z, (f z.1 - g z.2)^2 ∂Q := by
  have he := hs (g^2) 1
  simp only [ContinuousMap.pow_apply, ContinuousMap.one_apply, mul_one, one_mul] at he
  have hn : 0 ≤ ∫ z, (g z.1 - g z.2)^2 ∂Q := integral_nonneg fun _ => sq_nonneg _
  rw [integral_dist_sq, he] at hn
  have hd := hp (f - g)
  simp only [ContinuousMap.sub_apply, sub_mul, mul_sub] at hd
  have hi := fun a b : C(X, ℝ) => integrable_pair (Q := Q) a b
  rw [integral_sub ((hi f f).sub' (hi g f)) ((hi f g).sub' (hi g g)),
    integral_sub (hi f f) (hi g f), integral_sub (hi f g) (hi g g), hs g f] at hd
  rw [integral_dist_sq]
  linarith only [hn, hd]

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
