module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Differentiate the compactly translated integrand in time and
log aperture. The two scalar coefficients multiply the coordinate
projections in its Fréchet derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power.Smooth

open ContinuousLinearMap

def kernel (φ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (u : ℝ) :=
  φ (u - w.1) * F (u, w.2)

def gradient (φ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (w : ℝ × ℝ) (u : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  φ (u - w.1) • (A u w.2 • snd ℝ ℝ ℝ) +
    F (u, w.2) • (deriv φ (u - w.1) • -fst ℝ ℝ ℝ)

variable {φ : ℝ → ℝ} {F : ℝ × ℝ → ℝ} {A : ℝ → ℝ → ℝ} {w : ℝ × ℝ}

theorem derivative (hd : Differentiable ℝ φ) (u : ℝ)
    (ha : HasDerivAt (fun v => F (u, v)) (A u w.2) w.2) :
    HasFDerivAt (fun v => kernel φ F v u) (gradient φ F A w u) w := by
  have hs : HasFDerivAt (fun v : ℝ × ℝ => u - v.1) (-fst ℝ ℝ ℝ) w :=
    hasFDerivAt_fst.const_sub u
  exact ((hd _).hasDerivAt.comp_hasFDerivAt w hs).mul
    (ha.comp_hasFDerivAt w hasFDerivAt_snd)

theorem measurable (hc : Continuous φ) (hm : Measurable (fun u => F (u, w.2))) :
    Measurable (kernel φ F w) :=
  (hc.measurable.comp (measurable_id.sub_const w.1)).mul hm

theorem measurable_gradient (hc : Continuous φ) (hd : Continuous (deriv φ))
    (hm : Measurable (fun u => F (u, w.2))) (ha : Measurable (fun u => A u w.2)) :
    StronglyMeasurable (gradient φ F A w) := by
  have h₁ := (hc.measurable.comp (measurable_id.sub_const w.1)).stronglyMeasurable
  have h₂ := (hd.measurable.comp (measurable_id.sub_const w.1)).stronglyMeasurable
  exact (h₁.smul (ha.stronglyMeasurable.smul_const (snd ℝ ℝ ℝ))).add
    (hm.stronglyMeasurable.smul (h₂.smul_const (-fst ℝ ℝ ℝ)))

theorem gradient_norm (φ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (w : ℝ × ℝ) (u : ℝ) :
    ‖gradient φ F A w u‖ ≤ |φ (u - w.1)| * |A u w.2| +
      |F (u, w.2)| * |deriv φ (u - w.1)| := by
  unfold gradient
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_smul, norm_neg, norm_fst, norm_snd, mul_one, Real.norm_eq_abs]

end Power.Smooth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
