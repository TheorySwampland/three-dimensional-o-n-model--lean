module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Budget
import Mathlib.Algebra.Order.Chebyshev

/-! # Adjacent column discrepancies measured by wall predictions -/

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

variable {U V : Column}

theorem energy_nonneg (ν : Collision.State) (d : ℕ) (U : Column) :
    0 ≤ energy ν d U := Finset.sum_nonneg fun _ _ => sq_nonneg _

def price (ν : Collision.State) (Λ : Finset Site) (U : Column) : ℝ :=
  ∑ i, variance (gibbsAverage Λ (U i)) ν.toMeasure

theorem price_nonneg (ν : Collision.State) (Λ : Finset Site) (U : Column) :
    0 ≤ price ν Λ U := Finset.sum_nonneg fun _ _ => variance_nonneg _ _

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem energy_le (h : Interior Λ (gap d)) (hu : Ready U) :
    energy ν d U ≤ price ν Λ U :=
  Finset.sum_le_sum fun i _ => prediction_bound hν h (hu i)

theorem fee_eq (hx : Localized X) (hy : Localized Y) (d : ℕ) :
    fee ν d X Y = cross ν (gap (2*d)) (Y-X) Y := by
  have hc := axis.mem_reflect (Threshold.reflected hν).1
    (0-↑(2*gap (2*d):ℕ)) (hy.mem ν)
  rw [fee,size_sq hν hy]
  exact (covariance_sub_left (hy.mem ν) (hx.mem ν) hc).symm

theorem defect_sq (hu : Ready U) (hv : Ready V) (d : ℕ) :
    (defect ν d U V)^2 ≤ energy ν (2*d) (V-U) * energy ν (2*d) V := by
  let f := fun i => size ν (gap (2*d)) (V i - U i)
  let g := fun i => size ν (gap (2*d)) (V i)
  have h : |defect ν d U V| ≤ ∑ i, f i * g i := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [fee_eq hν (hu i) (hv i)]
    exact abs_cross hν ((hv i).sub (hu i)) (hv i) _
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)

theorem defect_price (hu : Ready U) (hv : Ready V) (h : Interior Λ (gap (2*d))) :
    (defect ν d U V)^2 ≤ price ν Λ (V-U) * price ν Λ V := by
  refine (defect_sq hν hu hv d).trans ?_
  exact mul_le_mul (energy_le hν h (fun i => (hv i).sub (hu i))) (energy_le hν h hv)
    (energy_nonneg ..) (price_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
