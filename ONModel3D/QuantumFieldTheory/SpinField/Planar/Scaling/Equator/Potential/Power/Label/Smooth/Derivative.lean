module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Dominated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Table
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! The shifted table has a full derivative in the time and log-angle
variables. Neither an angular derivative of the endpoint reading nor
a time derivative of the lattice entropy is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M U : ℝ → ℝ → ℝ → ℝ}
  {B R p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {φ : ℝ → ℝ}

namespace Label

open Smooth

/-- The derivative is an ordinary integral of linear maps. -/
theorem differentiated (h : Label M B μ x y R) (hs : Sector M U B)
    (ht : Time φ) (hd : ContDiff ℝ 1 φ) (hp : 0 < p) {w : ℝ × ℝ} (hz : Real.exp w.2 < B) :
    Integrable (gradient φ (table M p μ x y) (price M p μ x y) w) ∧
    HasFDerivAt (table M p (μ.prod (distribution φ)) (shift x) (shift y))
      (∫ u, gradient φ (table M p μ x y) (price M p μ x y) w u) w := by
  let F := table M p μ x y
  let A := price M p μ x y
  obtain ⟨g, hg, he⟩ := h.dominated ht hd hp hz
  let S := {v : ℝ × ℝ | Real.exp v.2 < B ∧ ∀ u : ℝ,
    ‖kernel φ F v u‖ ≤ g u ∧ ‖gradient φ F A v u‖ ≤ g u}
  have hS : S ∈ 𝓝 w := he
  have hw : w ∈ S := mem_of_mem_nhds hS
  have hm (v : ℝ × ℝ) : AEStronglyMeasurable (kernel φ F v) volume :=
    (Smooth.measurable (w := v) (F := F) ht.continuous (h.measurable_table hp v.2)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (gradient φ F A w) volume :=
    (Smooth.measurable_gradient (w := w) (F := F) (A := A) ht.continuous hd.continuous_deriv_one
      (h.measurable_table hp w.2) (h.measurable_price hp w.2)).aestronglyMeasurable
  have hi := hg.mono' (hm w) (.of_forall fun u => (hw.2 u).1)
  have hj := hg.mono' hm' (.of_forall fun u => (hw.2 u).2)
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := kernel φ F) (F' := gradient φ F A) hS (.of_forall hm) hi hm'
    (.of_forall fun u v hv => (hv.2 u).2) hg
    (.of_forall fun u v hv => Smooth.derivative (w := v) (F := F) (A := A)
      (hd.differentiable one_ne_zero) u
      (h.derivative hs hp hv.1 u))
  refine ⟨hj, hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [hS] with v hv
  exact h.convolution ht hp hv.1.le v.1

/-- The signed time derivative acts on the test alone. -/
theorem time_derivative (h : Label M B μ x y R) (hs : Sector M U B)
    (ht : Time φ) (hd : ContDiff ℝ 1 φ) (hp : 0 < p) {t z : ℝ} (hz : Real.exp z < B) :
    fderiv ℝ (table M p (μ.prod (distribution φ)) (shift x) (shift y)) (t, z) (1, 0) =
      ∫ u, -deriv φ (u - t) * table M p μ x y (u, z) := by
  obtain ⟨hi, he⟩ := h.differentiated hs ht hd hp (w := (t, z)) hz
  rw [he.fderiv, ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  exact .of_forall fun u => by
    simp only [Smooth.gradient, add_apply, smul_apply, ContinuousLinearMap.coe_snd',
      neg_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, zero_add]
    ring

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
