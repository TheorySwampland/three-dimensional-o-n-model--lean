module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Two disjoint restrictions of one angular configuration
have the joint pinned density. Independent configurations have
the product of the two marginal densities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I] {S T : Finset I}
    {W : (I → Circle) → ℝ} {F : (I → Circle) → (I → Circle) → ℝ}

theorem diagonal (hd : Disjoint S T) (hw : Continuous W) (hf : Continuous F.uncurry)
    (hl : ∀ b z w, (∀ i ∈ S, z i = w i) → F z b = F w b)
    (hr : ∀ a z w, (∀ i ∈ T, z i = w i) → F a z = F a w) :
    (∫ z, F z z * W z ∂XY.product I) =
      ∫ a, ∫ b, F a b * joint S T W a b ∂XY.product I ∂XY.product I := by
  have hu : Continuous fun z => F z z * W z :=
    (hf.comp (continuous_id.prodMk continuous_id)).mul hw
  rw [← integral_pinned_one S hu]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hc : Continuous (F a) := hf.comp (continuous_const.prodMk continuous_id)
  refine Eq.trans ?_ (pinned_integral_mul hd hw hc (hr a) a)
  rw [pinned, pinned]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  exact congrArg (· * W (fixAngles S a z))
    (hl (fixAngles S a z) _ a (fun _ hi => ite_eq_left hi))

theorem independent (hw : Continuous W) (hf : Continuous F.uncurry)
    (hl : ∀ b z w, (∀ i ∈ S, z i = w i) → F z b = F w b)
    (hr : ∀ a z w, (∀ i ∈ T, z i = w i) → F a z = F a w) :
    (∫ a, ∫ b, F a b * (W a * W b) ∂XY.product I ∂XY.product I) =
      ∫ a, ∫ b, F a b * (pinned S W a * pinned T W b) ∂XY.product I ∂XY.product I := by
  let A (a : I → Circle) := ∫ b, F a b * pinned T W b ∂XY.product I
  have ha : Continuous A := by
    have h : Continuous (Function.uncurry (fun a b => F a b * pinned T W b)) :=
      hf.mul ((continuous_pinned T hw).comp continuous_snd)
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := XY.product I) h isCompact_univ
  have hs (a b : I → Circle) (he : ∀ i ∈ S, a i = b i) : A a = A b :=
    integral_congr_ae (ae_of_all _ fun z => congrArg (· * pinned T W z) (hl z _ _ he))
  have he (a) : A a = ∫ b, F a b * W b ∂XY.product I :=
    integral_pinned T hw (hf.comp (continuous_const.prodMk continuous_id)) (hr a)
  have hh := (integral_pinned S hw ha hs).symm
  calc
    _ = ∫ a, A a * W a ∂XY.product I := by
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      dsimp only
      rw [he, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      dsimp only
      rw [mul_right_comm, mul_assoc]
    _ = ∫ a, A a * pinned S W a ∂XY.product I := hh
    _ = _ := by
      unfold A
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      dsimp only
      rw [mul_right_comm, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
