module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Orthogonal
import Mathlib.Tactic

/-! Contract one index of a family of stabilizer intertwiners.
In the separated basis the squared norm of the resulting vector
is bounded by the total squared Hilbert–Schmidt norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}
variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ (Carrier d))
  (F : ι → IntertwiningMap (restrict R) U)

open Finset

def square := ∑ i, ∑ j, ‖F i (e j)‖ ^ 2

omit [CompleteSpace W]

theorem vector_sum (c : ι → ℂ) (y : ι → W) (hc : ∑ i, ‖c i‖ ^ 2 ≤ 1) :
    ‖∑ i, c i • y i‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖y i‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  exact he.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hc)

def mix (A : Module.End ℂ (Carrier d)) (j : ι) : IntertwiningMap (restrict R) U :=
  ∑ i, ⟪A (e j),e i⟫_ℂ • F i

theorem mix_apply (A : Module.End ℂ (Carrier d)) (j : ι) (x : Carrier d) :
    mix e F A j x = ∑ i, ⟪A (e j),e i⟫_ℂ • F i x := by
  simp only [mix, IntertwiningMap.sum_apply, IntertwiningMap.smul_apply]

theorem sum_mix (A : Module.End ℂ (Carrier d)) :
    ∑ i, F i (A.adjoint (e i)) = ∑ j, mix e F A j (e j) := by
  simp_rw [mix_apply, ← LinearMap.adjoint_inner_right, ← map_smul]
  rw [sum_comm (f := fun j i => F i (⟪e j,A.adjoint (e i)⟫_ℂ • e j))]
  exact sum_congr rfl fun i _ => by rw [← map_sum, e.sum_repr']

theorem synthesis (hs : Separated R U e) (A : Module.End ℂ (Carrier d))
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ‖∑ i, F i (A.adjoint (e i))‖ ^ 2 ≤ square e F := by
  rw [sum_mix, pythagoras _ (fun i j hij => hs _ _ i j hij), square, sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [mix_apply]
  apply vector_sum
  rw [e.sum_sq_norm_inner_left]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hA (e j)) 2).trans_eq
    (by rw [e.orthonormal.norm_eq_one,one_pow])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
