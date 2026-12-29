module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Axial

/-! Pass a compact positive source through the increasing free volumes.
The same box carries its two transverse readings and its axial mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box

open Critical MeasureTheory Filter Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Collision (State UnitFn Window)
open scoped Topology

variable {S : LatticeFamily} {ν : State} {q f g : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing)

include hν hS

theorem volume_limit {F : Field 2 → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => ∫ ω, F ω ∂(law (XY.freeLaw betaChi Λ) S z a).toMeasure) atTop
      (𝓝 (∫ ω, F ω ∂(law ν S z a).toMeasure)) := by
  have hd := (lattice_scaled hS z).continuous a
  have hc := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hF.comp hd⟩ : C(SpinConfiguration 2,ℝ))
  have ht : Tendsto (XY.freeLaw betaChi) atTop (𝓝 ν) := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le (Ω := id) fun Λ => eventually_ge_atTop Λ
  simp only [law,ProbabilityMeasure.toMeasure_map,
    integral_map hd.measurable.aemeasurable hF.aestronglyMeasurable]
  exact (hc.tendsto _).comp ht

theorem tilt_limit (hq : Window q) {F : Field 2 → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => StatisticalMechanics.LeeYang.mean (Current.Twist.action Λ (weights z a Λ q))
      (fun η => F (draw S z a Λ η))) atTop
      (𝓝 ((∫ ω, F ω * exp (field q ω) ∂(law ν S z a).toMeasure) / partition (law ν S z a) q)) := by
  have hp := (continuous_field q).rexp
  have hz := partition_pos (FirstZero.law_regular hν hS z a) hq
  have ht := (volume_limit hν hS z a (hF.mul hp)).div (volume_limit hν hS z a hp) hz.ne'
  refine ht.congr' ?_
  filter_upwards [sample hS z a hq.1] with Λ hΛ
  dsimp only [Pi.div_apply]
  rw [expectation hS z a Λ (hF.mul hp),expectation hS z a Λ hp]
  simp only [Pi.mul_apply,field,hΛ]
  exact quotient _ _

theorem axial_limit (hq : Window q) (hf : Window f) :
    Tendsto (fun Λ => axial (weights z a Λ q) (weights z a Λ f)) atTop
      (𝓝 (mean (law ν S z a) q f)) := by
  refine (tilt_limit hν hS z a hq (continuous_field f)).congr' ?_
  filter_upwards [sample hS z a hf.1] with Λ hΛ
  simp only [field,hΛ,axial]

theorem pair_limit (hq : Window q) (hf : Window f) (hg : Window g) :
    Tendsto (fun Λ => pair (weights z a Λ q) (weights z a Λ f) (weights z a Λ g)) atTop
      (𝓝 (transverse (law ν S z a) q f g)) := by
  have hc (p : RealTest) : Continuous (fun ω : Field 2 => ω (componentTest 1 p)) :=
    continuous_eval_const _
  refine (tilt_limit hν hS z a hq ((hc f).mul (hc g))).congr' ?_
  filter_upwards [sample hS z a hf.1,sample hS z a hg.1] with Λ h₁ h₂
  simp only [Pi.mul_apply,h₁,h₂,pair]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box
