module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Gaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass to the replica limit inside the integral over the spin
copies. The magnetic contribution can be any continuous function
of their joint configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

def signals (X : ℝ) (j : White.Tag) (ω : Fin k → Channel.Field) : Fin k → Channel.Vector :=
  fun i => White.signal X j (ω i)

theorem continuous_signals (X : ℝ) (j : White.Tag) :
    Continuous (signals (k := k) X j) :=
  continuous_pi fun i => (White.continuous_signal X j).comp (continuous_apply i)

theorem packet_integral (μ : Channel.State) (X : ℝ) (D : Finset White.Tag)
    {g : (Fin k → Channel.Field) → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ ω, g ω * ∏ j ∈ D, packet (signals X j ω) n
      ∂Measure.pi fun _ => μ.toMeasure) atTop
      (𝓝 (∫ ω, g ω * (∫ z, ∏ i, gaussian X D z (ω i) ∂White.noise)
        ∂Measure.pi fun _ => μ.toMeasure)) := by
  choose B hB using fun j => packet_bound (continuous_signals (k := k) X j)
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => L * ∏ j ∈ D, B j)
    (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · exact (hg.mul (continuous_finsetProd D fun j _ =>
      (continuous_packet n).comp (continuous_signals X j))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs (∏ j ∈ D, _), Finset.abs_prod]
    have hl := hL ω (Set.mem_univ _)
    exact mul_le_mul hl
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hB j ω n))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((norm_nonneg _).trans hl)
  · rw [gaussian_moment]
    exact (tendsto_finsetProd D fun j _ => packet_tendsto (signals X j ω)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
