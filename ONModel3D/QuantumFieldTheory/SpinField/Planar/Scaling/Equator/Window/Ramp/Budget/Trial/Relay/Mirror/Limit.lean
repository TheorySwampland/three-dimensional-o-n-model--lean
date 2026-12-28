module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-! Take the finite-volume covariance sum to the infinite free state.
Full-lattice centering of the left family suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Stress.Fixed
open Plan.Scale (State Growth)
open Smoothing.Spacing (Family Mirrors)

variable {ν : State} {α C B : ℝ} {k r d h : ℕ} {x : Site} {ι : Type} [Fintype ι]
    {X Y : ι → Observable}
open Filter
open scoped Topology

private theorem tendsto_read (hν : IsFreeBoundaryState betaChi ν)
    {f : Observable} (hf : Continuous f) :
    Tendsto (fun n => ∫ σ, f σ ∂(XY.freeLaw betaChi (box n)).toMeasure)
      atTop (𝓝 (∫ σ, f σ ∂ν.toMeasure)) := by
  have ht : Tendsto (fun n => XY.freeLaw betaChi (box n)) atTop (𝓝 ν) := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact XY.tendsto_freeLaw NonGaussian.Threshold.betaChi_pos.le eventually_subset_box
  exact ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨f, hf⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp ht

theorem Finite.limit (a : Finite ν k B) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hd : k * r ≤ d) (hx : 4 * (d : ℝ) ≤ ‖x‖)
    (hX : Family ν r X) (hc : ∀ i, Continuous (Y i))
    (hl : ∀ i, DependsOn (Y i) (move x (box r) : Set Site))
    (he : ∀ i σ, Y i (rotateConfig (XY.spinMul (-1)) σ) = Y i σ)
    (hb : ∀ σ, ∑ i, |Y i σ| ≤ 2) :
    (∑ i, Real.sqrt |∫ σ, X i σ * Y i σ ∂ν.toMeasure|) ≤
      B * (amplitude ν d / amplitude ν r) := by
  let μ (n : ℕ) := (XY.freeLaw betaChi (box n)).toMeasure
  let cov (i : ι) (n : ℕ) := (∫ σ, X i σ * Y i σ ∂μ n) -
    (∫ σ, X i σ ∂μ n) * (∫ σ, Y i σ ∂μ n)
  have hcov (i : ι) : Tendsto (cov i) atTop (𝓝 (∫ σ, X i σ * Y i σ ∂ν.toMeasure)) := by
    have hi := tendsto_read hν (hX.continuous i)
    have hj := tendsto_read hν (hc i)
    have hjoint := tendsto_read hν ((hX.continuous i).fun_mul (hc i))
    simpa only [hX.centered i, zero_mul, sub_zero] using hjoint.sub (hi.mul hj)
  have ht (i : ι) : Tendsto (fun n => Real.sqrt |cov i n|) atTop
      (𝓝 (Real.sqrt |∫ σ, X i σ * Y i σ ∂ν.toMeasure|)) :=
    (hcov i).abs.sqrt
  refine le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => ht i)) ?_
  filter_upwards [eventually_subset_box (neighborhood (box d)),
    eventually_subset_box (neighborhood (move x (box d)))] with n hn hm
  exact a r d hr hd x hx (box n) hn hm X Y hX hc hl he hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror
end
