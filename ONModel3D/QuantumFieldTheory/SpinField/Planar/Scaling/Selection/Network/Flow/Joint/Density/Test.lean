module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Detector
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Scalar tests on a sampled row. Right multiplication by an
inverse period power drops out on the fixed directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period
open Module
open scoped Matrix

variable {R J ι : Type} [CommRing R] [CommRing J] [Algebra ℝ R] [Algebra ℝ J]
    [Fintype ι] [DecidableEq ι]

def row (π : R →ₐ[ℝ] J) (T : ι → J) (v : ι → R) := ∑ i, π (v i) * T i

def test (π : R →ₐ[ℝ] J) (a : J) (μ : Dual ℝ J) : Dual ℝ R :=
  μ.comp ((LinearMap.mulRight ℝ a).comp π.toLinearMap)

omit [DecidableEq ι] in
theorem row_sum (π : R →ₐ[ℝ] J) (T : ι → J) {p : ℕ → ι → R} {q : ι → R}
    (h : ∀ i (ν : Dual ℝ R), HasSum (fun n => ν (p n i)) (ν (q i))) (μ : Dual ℝ J) :
    HasSum (fun n => μ (row π T (p n))) (μ (row π T q)) := by
  simp only [row,map_sum]
  exact hasSum_sum fun i _ => h i (test π (T i) μ)

omit [DecidableEq ι] in
theorem row_diff (π : R →ₐ[ℝ] J) (T : ι → J) (v w : ι → R) (c : R) :
    row π T (fun i => v i - c * w i) = row π T v - π c * row π T w := by
  simp only [row,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem stable (π : R →ₐ[ℝ] J) {T : ι → J} {A : Matrix ι ι R}
    (h : π.toRingHom.mapMatrix A *ᵥ T = T) (n : ℕ) :
    π.toRingHom.mapMatrix (A^n) *ᵥ T = T := by
  induction n with
  | zero => rw [pow_zero,map_one,Matrix.one_mulVec]
  | succ n ih => rw [pow_succ,Letter.Period.Mark.action,h,ih]

variable {I B : Type}
    [Fintype I] [Fintype B]

theorem split_row (π : R →ₐ[ℝ] J) (T : I → J) (v : I → R) (w : B → I → R)
    (a c : B → R) :
    row π T (fun i => v i - ∑ q, w q i * a q * c q) =
      row π T v - ∑ q, π (c q) * π (a q) * row π T (w q) := by
  simp only [row,map_sub,map_sum,map_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_)
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
