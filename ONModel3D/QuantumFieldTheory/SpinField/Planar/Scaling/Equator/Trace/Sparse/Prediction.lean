module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Wall

/-! # Reflection covariance survives two actual Gibbs updates -/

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

private theorem mem {X : Observable} (hx : Local (upper 0 (-(k:ℤ))) X) (ν : Collision.State) :
    MemLp X 2 ν.toMeasure := by
  obtain ⟨_,_,_,h⟩ := hx.restrict ν
  exact h.memLp

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem update_left (h : Interior Λ k) (hx : Localized X) (hy : Local (upper 0 (-(k:ℤ))) Y) :
    cross ν k (gibbsAverage Λ X) Y = cross ν k X Y := by
  let Z := axis.reflect (0 - ↑(2*k:ℕ)) Y
  have hm : MemLp Z 2 ν.toMeasure :=
    axis.mem_reflect (Threshold.reflected hν).1 _ (mem hy ν)
  have hb : IsBoundedObservable Z := by
    unfold Z
    rw [show (0 - ↑(2*k:ℕ) : ℤ) = 2 * (-(k:ℤ)) by omega]
    exact bounded_flip hy.1 0 _
  have hi : (∫ σ, gibbsAverage Λ X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
    (integral_update_of_gibbs (free_isGibbs hν) Λ (hx.1.integrable ν)).symm
  change covariance (gibbsAverage Λ X) Z ν.toMeasure = covariance X Z ν.toMeasure
  rw [covariance_eq_sub (mem (h.update hx) ν) hm,covariance_eq_sub (hx.mem ν) hm,hi]
  exact congrArg (· - _) (Stress.Fixed.integral_gibbsAverage_mul
    (free_isGibbs hν) hx.1 hb (h.reflect hy))

theorem update_cross (h : Interior Λ k) (hx : Localized X) (hy : Localized Y) :
    cross ν k (gibbsAverage Λ X) (gibbsAverage Λ Y) = cross ν k X Y := by
  have hc : cross ν k X (gibbsAverage Λ Y) = cross ν k (gibbsAverage Λ Y) X :=
    axis.pair_comm (Threshold.reflected hν).1 _ (hx.mem ν) (mem (h.update hy) ν) _
  rw [update_left hν h hx (h.update hy),hc,update_left hν h hy (hx.above k),cross_comm hν hy hx]

/-- Only the genuine Gibbs predictions are squared. The raw stencil
can have arbitrarily large variance before the update. -/
theorem prediction_bound (h : Interior Λ k) (hx : Localized X) :
    size ν k X ^ 2 ≤ variance (gibbsAverage Λ X) ν.toMeasure := by
  rw [size_sq hν hx,← update_cross hν h hx hx]
  exact axis.pair_le_variance (Threshold.reflected hν).1 _ (mem (h.update hx) ν) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
