module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Turn
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The joint law of two field insertions passes through their actual
square-integrable limits. In particular one insertion may be the entire
sphere, including the region of the second insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology BoundedContinuousFunction

variable {μ : FieldLaw 2} {c Δ : ℝ}

def joint (X Y : Lp ℝ 2 μ.toMeasure) :=
  μ.toMeasure.map (fun u => (X u,Y u))

theorem joint_integral (X Y : Lp ℝ 2 μ.toMeasure) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    (∫ z, F z ∂joint X Y) = ∫ u, F (X u,Y u) ∂μ.toMeasure :=
  integral_map (((Lp.stronglyMeasurable X).measurable.prodMk
    (Lp.stronglyMeasurable Y).measurable).aemeasurable) hF.aestronglyMeasurable

private theorem approach {X Y : Lp ℝ 2 μ.toMeasure} {x y : ℕ → Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y)) (F : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, F z ∂joint (x n) (y n)) atTop (𝓝 (∫ z, F z ∂joint X Y)) := by
  simp only [joint_integral _ _ F.continuous.measurable]
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨i,hi,hi'⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hk)).exists_seq_tendsto_ae
  obtain ⟨j,hj,hj'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy.comp (hk.comp hi.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨i ∘ j,?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => (F.continuous.measurable.comp (((Lp.stronglyMeasurable _).measurable).prodMk
      (Lp.stronglyMeasurable _).measurable)).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => F.norm_coe_le_norm _) ?_
  filter_upwards [hi',hj'] with u hu hv
  exact (F.continuous.tendsto _).comp ((hu.comp hj.tendsto_atTop).prodMk_nhds hv)

theorem joint_limit {X Y Z W : Lp ℝ 2 μ.toMeasure} {x y z w : ℕ → Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hz : Tendsto z atTop (𝓝 Z)) (hw : Tendsto w atTop (𝓝 W))
    (he : ∀ n, joint (x n) (y n) = joint (z n) (w n)) :
    joint X Y = joint Z W := by
  unfold joint
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  exact tendsto_nhds_unique_of_eventuallyEq (approach hx hy F) (approach hz hw F)
    (.of_forall fun n => by dsimp only; rw [he n])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
