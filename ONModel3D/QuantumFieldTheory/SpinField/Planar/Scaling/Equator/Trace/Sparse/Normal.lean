module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Normal

/-! # Time derivative from the actual spin reflection spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open StatisticalMechanics.Stiffness.Continuity (pair_moments)
open Stress.Fixed.Construction.Displacement (heat_square_le)

theorem normal (hν : IsFreeBoundaryState betaChi ν) (hx : Localized X) (k : ℕ) :
    ((k:ℝ)+1) * size ν (2*k) (incr (Difference.step 0) X) ≤ size ν k X := by
  have hr := (Threshold.reflected hν).1
  obtain ⟨U,rfl⟩ := hx.side ν
  have hs : U.support ⊆ {x | -(2*(k:ℤ)) ≤ axis.ht x} := by
    intro x h
    exact le_trans (show -(2*(k:ℤ)) ≤ 0 by omega) (U.above h)
  obtain ⟨m,hm⟩ := pair_moments axis hr U.finite hs U.regular
  have he : ∀ j : ℕ, (∫ t, (t:ℝ)^j ∂m.toMeasure) =
      axis.reflectedCov ν.toMeasure (-(2*(k:ℤ)) - j) U.value := hm
  have hi := heat_square_le m k
  rw [he,he,he,he] at hi
  have ht : Difference.step 0 = (1:ℕ) • axis.v := by rw [one_smul]; rfl
  rw [mul_comm,← le_div_iff₀ (by positivity),← one_div_mul_eq_div]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (size_nonneg ..))
  rw [mul_pow,size_sq hν (hx.step _),size_sq hν hx,ht]
  rw [cross_self,cross_self,Normal.reflectedCov_incr axis hr _ 1 U.regular.memLp]
  rw [show -(2*(k:ℤ)) - ↑(2*k:ℕ) = 0 - ↑(2*(2*k):ℕ) by omega,
    show -(2*(k:ℤ)) - ↑(2*k+2:ℕ) = 0 - ↑(2*(2*k):ℕ) - 2*(↑(1:ℕ):ℤ) by omega,
    show -(2*(k:ℤ)) - ↑(2*k+1:ℕ) = 0 - ↑(2*(2*k):ℕ) - ↑(1:ℕ) by omega,
    show -(2*(k:ℤ)) - ↑(0:ℕ) = 0 - ↑(2*k:ℕ) by omega,add_comm] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
