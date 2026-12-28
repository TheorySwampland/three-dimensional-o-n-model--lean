module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # Local spin prediction controls the centered time mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

open Stress.Fixed (prediction prediction_nonneg)
open Prediction (turn turn_support turn_bounded turn_prediction turn_integral)
open Stress.Fixed.Construction.Mesh.Grid (centered)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem turn_center (hx : Measurable X) :
    centered ν (turn 0 X) = turn 0 (center ν X) := by
  have he : (∫ σ, turn 0 X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
    Stress.Fixed.integral_signedPermutation (Threshold.reflected hν).1.cubic
      (Equiv.swap 0 2) (fun _ => false) hx
  funext σ
  rw [centered,he]
  rfl

theorem size_mirror (hx : Measurable X) (k : ℕ) :
    size ν k X = Stress.Fixed.Shell.mirror ν (centered ν (turn 0 X)) k := by
  have hc : Measurable (center ν X) := hx.sub measurable_const
  have hm := axis.mirror_preserving (Threshold.reflected hν).1 (0-↑(2*k:ℕ))
  have he : (∫ σ, axis.reflect (0-↑(2*k:ℕ)) X σ ∂ν.toMeasure) =
      ∫ σ, X σ ∂ν.toMeasure := Stress.Fixed.Construction.Transfer.invariant hm hx
  have ha : axis.mirror (0-↑(2*k:ℕ)) = axisReflection 0 (-(2*(k:ℤ))) := by
    rw [axis,Normal.axis_mirror,show (0-↑(2*k:ℕ):ℤ) = -(2*(k:ℤ)) by omega]
    rfl
  rw [turn_center hν hx,Stress.Fixed.Shell.mirror,turn_integral hν 0 hc,
    size,cross_self,Normal.reflectedCov,ProbabilityTheory.covariance,he]
  simp only [center,Normal.reflect,ha]

theorem decay :
    ∃ C : ℝ, 0 < C ∧ ∀ r k : ℕ, 1 ≤ r → 9*r ≤ k →
      ∀ F : Observable, IsBoundedObservable F → DependsOn F (box r : Set Site) →
        size ν k F ≤ C * ((r:ℝ) / k) ^ (1/2:ℝ) * prediction F r := by
  obtain ⟨C,hC,h⟩ := Stress.Fixed.Gap.Free.Reading.Cluster.mirror_decay hν Current.bounded_twist
  refine ⟨C,hC,fun r k hr hk F hf hs => ?_⟩
  rw [size_mirror hν hf.1]
  simpa only [turn_prediction] using
    h r k hr hk _ (turn_bounded 0 hf) (turn_support 0 hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
