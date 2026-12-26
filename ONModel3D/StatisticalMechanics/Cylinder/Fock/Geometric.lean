module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Character
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Euler
import Mathlib.Tactic

/-! Grouping a product of geometric series by the total number of occupied slots gives one determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

variable {I : Type} [Fintype I] [DecidableEq I] {z : I → ℂ} {t : ℂ}

omit [DecidableEq I] in
theorem scale_count {n : ℕ} (c : Count I n) (t : ℂ) (z : I → ℂ) :
    (∏ i, (t * z i) ^ c.qty i) = t ^ n * ∏ i, z i ^ c.qty i := by
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, c.total]

theorem geometric (hz : ∀ i, ‖z i‖ = 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => t ^ n * homogeneous z n) (∏ i, (1 - t * z i))⁻¹ := by
  have h (i : I) : HasSum (fun n : ℕ => (t * z i) ^ n) (1 - t * z i)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rwa [norm_mul, hz, mul_one])
  have hp := Energy.pi_prod (fun i n => (t * z i) ^ n) (fun i => (h i).summable)
  have hs : (∏ i, ∑' n : ℕ, (t * z i) ^ n) = (∏ i, (1 - t * z i))⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun i _ => (h i).tsum_eq
  rw [hs, ← (flatten I).hasSum_iff] at hp
  refine hp.sigma fun n => ?_
  change HasSum (fun c : Count I n => ∏ i, (t * z i) ^ c.qty i) (t ^ n * homogeneous z n)
  simp only [scale_count, homogeneous, mul_sum]
  exact hasSum_fintype _

theorem determinant_sum {z : Axis N → ℂ} {P Q : Matrix (Axis N) (Axis N) ℂ}
    (hz : ∀ i, ‖z i‖ = 1) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h : W g * P = P * Matrix.diagonal z) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => t ^ n * homogeneous z n) (1 - t • W g).det⁻¹ := by
  rw [determinant hPQ hQP h]
  exact geometric hz ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
