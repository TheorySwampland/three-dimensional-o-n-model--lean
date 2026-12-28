module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Adjustment

/-! # A genuine Gibbs refresh contributes zero reflected cost -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open ProbabilityTheory
open StatisticalMechanics hiding shift
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Shell.Slide (bounded_flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
variable {Λ : Finset Site}

def refresh (Λ : Finset Site) (U : Column) : Column := fun i => gibbsAverage Λ (U i)

theorem refresh_ready (hΛ : Interior Λ 0) {U : Column} (hu : Ready U) :
    Ready (refresh Λ U) := by
  intro i
  simpa only [Nat.cast_zero,neg_zero] using! hΛ.update (hu i)

theorem residual_zero (Λ : Finset Site) (hx : IsBoundedObservable X) :
    gibbsAverage Λ (X - gibbsAverage Λ X) = 0 := by
  funext σ
  have hc : gibbsAverage Λ (gibbsAverage Λ X) σ = gibbsAverage Λ X σ := by
    rw [Stress.Fixed.gibbsAverage_finite (hx.gibbsAverage Λ).1]
    simp only [Stress.Fixed.gibbsAverage_fill hx.1]
    rw [← integral_patternLaw]
    simp
  change (∫ τ, (X - gibbsAverage Λ X) τ ∂(updateLaw betaChi Λ σ).toMeasure) = 0
  rw [integral_sub' (hx.integrable _) ((hx.gibbsAverage Λ).integrable _)]
  exact sub_eq_zero.mpr hc.symm

theorem adjustment_refresh (hν : IsFreeBoundaryState betaChi ν) (hΛ : Interior Λ 0)
    {U : Column} (hu : Ready U) (d : ℕ) :
    Adjustment ν d (divergence (U - refresh Λ U)) 0 := by
  have hA : Interior Λ (gap d) := by
    intro x hx
    have h := hΛ _ hx
    omega
  have hr := refresh_ready hΛ hu
  refine Adjustment.of_update hν hA (U := U - refresh Λ U)
    (fun i => (hu i).sub (hr i)) rfl le_rfl ?_
  intro i
  rw [Pi.sub_apply,refresh,residual_zero Λ (hu i).1]
  simp

theorem Adjustment.correct (hν : IsFreeBoundaryState betaChi ν) {a : ℝ}
    (h : Adjustment ν d X a) {U : Column} (hu : Ready U) (hΛ : Interior Λ 0) :
    Adjustment ν d (X + divergence (U - refresh Λ U)) a := by
  simpa only [add_zero] using h.add hν (adjustment_refresh hν hΛ hu d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
