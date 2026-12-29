module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Reflect

/-! Reflection of the stress secant when the support and the step
are chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Displacement (inBox_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

private theorem long_local {q r : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hU : ∀ i j, Displacement.InBox ν q (fun σ => U σ i j)) (j : Fin 3) :
    Displacement.InBox ν (q+r) (jump U j r) :=
  Displacement.InBox.sum fun i _ =>
    ((hU i j).move hν (stride_mem r i)).sub ((hU i j).enlarge (by omega))

theorem long_sq {q r N : ℕ} (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box q : Set Site))
    (hr : q+r ≤ N) (j : Fin 3) :
    Shell.mirror ν (jump U j r) N ^ 2 =
      ∑ i, ∑ k, sign k * sign j *
        (cross ν U j i k (stride (2*N) 2 + flip (stride r k) - stride r i) -
         cross ν U j i k (stride (2*N) 2 + flip (stride r k)) -
         cross ν U j i k (stride (2*N) 2 - stride r i) +
         cross ν U j i k (stride (2*N) 2)) := by
  have h := long_local (r := r) hν (fun i k => inBox_bounded ν (hb i k) (hs i k)) j
  rw [Shell.mirror_sq hν h.measurable h.memLp h.dependsOn hr]
  let F := fun i => incr (stride r i) (fun σ => U σ i j)
  let G := fun i (σ : SpinConfiguration 2) => F i (σ ∘ axisReflection 2 (2*N))
  have hf (i) : IsBoundedObservable (F i) := ((hb i j).translate _).sub (hb i j)
  have hg (i) : IsBoundedObservable (G i) := (hf i).reindex _
  simp only [jump,Finset.sum_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∫ σ, ∑ i, ∑ k, F i σ * G k σ ∂ν.toMeasure) = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ((hf i).mul (hg k)).integrable ν]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => ((hf i).mul (hg k)).integrable ν]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold G F
  simp only [reflected_delta hU,mul_left_comm _ (sign k * sign j)]
  rw [integral_const_mul]
  exact congrArg (sign k * sign j * ·) (cross_difference hν hb j i k _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
