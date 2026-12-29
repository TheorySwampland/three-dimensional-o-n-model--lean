module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import NonzeroQFT.RegularityPropagation

/-! Compact spectral and physical windows give entire coefficients,
including at both real edges of the Lorentz strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set Metric
open Critical.Rotation (EnergyPoint)
open Turn (Event)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)
open scoped Topology

variable {σ : Measure EnergyPoint} [IsLocallyFiniteMeasure σ]
    {Y : EnergyPoint → ℂ} {f : Event → ℝ}

def integrand (Y : EnergyPoint → ℂ) (f : Event → ℝ) (ζ : ℂ) (p : Boost.Sample) : ℂ :=
  Boost.amplitude Y f p * wave ζ p.2 p.1

def curve (σ : Measure EnergyPoint) (Y : EnergyPoint → ℂ) (f : Event → ℝ) (ζ : ℂ) : ℂ :=
  ∫ p, integrand Y f ζ p ∂σ.prod volume

private theorem outside {ζ : ℂ} {p : Boost.Sample}
    (h : p ∉ tsupport Y ×ˢ tsupport f) : integrand Y f ζ p = 0 := by
  by_cases hY : p.1 ∈ tsupport Y
  · have hf : p.2 ∉ tsupport f := fun h' => h ⟨hY,h'⟩
    simp [integrand,Boost.amplitude,image_eq_zero_of_notMem_tsupport hf]
  simp [integrand,Boost.amplitude,image_eq_zero_of_notMem_tsupport hY]

theorem entire (hY : Continuous Y) (hk : HasCompactSupport Y) (hf : Continuous f)
    (hc : HasCompactSupport f) : Differentiable ℂ (curve σ Y f) := by
  let K := tsupport Y ×ˢ tsupport f
  have hK : IsCompact K := IsCompact.prod hk hc
  let μ := (σ.prod (volume : Measure Event)).restrict K
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have he : curve σ Y f = fun ζ => ∫ p, integrand Y f ζ p ∂μ := by
    funext ζ
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp => outside hp).symm
  rw [he]
  have ha : Continuous (Function.uncurry (integrand Y f)) := by
    unfold Function.uncurry integrand Boost.amplitude wave exponent
    fun_prop
  intro z
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z 1).prod hK).exists_bound_of_continuousOn ha.continuousOn
  have hh : DifferentiableOn ℂ (fun ζ => ∫ p, integrand Y f ζ p ∂μ) (ball z 1) := by
    refine differentiableOn_integral_of_bounded_holomorphic (H := integrand Y f)
      (B := max B 0) isOpen_ball ?_ ?_ ?_
    · intro p
      apply Differentiable.differentiableOn
      unfold integrand wave exponent
      fun_prop
    · intro ζ _
      exact (ha.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro ζ hζ p
      by_cases hp : p ∈ K
      · exact (hB (ζ,p) ⟨ball_subset_closedBall hζ,hp⟩).trans (le_max_left _ _)
      · rw [outside hp,norm_zero]
        exact le_max_right _ _
  exact hh.differentiableAt (ball_mem_nhds _ one_pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
