module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The third-power tail is summable against centered two-point shells with quadratic growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

open NonGaussian.Threshold (twoPoint_nonneg boxSum_pos boxSum_scale)
open Critical (mem_box_norm slidingConstant slidingConstant_pos)

def decay (N : ℕ) (i : Site) := ((1+‖i‖/(N:ℝ))^3)⁻¹

variable {N : ℕ}

theorem layer (hN : 0 < N) (J : ℕ) (hi : i ∈ box (2^J*N)) :
    decay N i ≤ 8 * ∑ k ∈ Finset.range (J+1), (1/8:ℝ)^k *
      (if i ∈ box (2^k*N) then 1 else 0) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hs (J : ℕ) : 0 ≤ ∑ k ∈ Finset.range (J+1),
      (1/8:ℝ)^k * (if i ∈ box (2^k*N) then 1 else 0) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
  have hq : 0 ≤ ‖i‖/N := by positivity
  induction J with
  | zero =>
    rw [pow_zero,one_mul] at hi
    simp only [zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,ite_eq_left hi]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hq))).trans (by norm_num)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : i ∈ box (2^J*N)
    · refine (ih h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by norm_num))
      exact mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
    · have hu : (2:ℝ)^J ≤ ‖i‖/N := by
        rw [le_div_iff₀ hn]
        exact_mod_cast (not_le.mp fun he => h (mem_box_norm.mpr he)).le
      rw [ite_eq_left hi,mul_one]
      calc
        decay N i ≤ (((2:ℝ)^J)^3)⁻¹ := inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (hu.trans (le_add_of_nonneg_left zero_le_one)) 3)
        _ = 8 * (1/8:ℝ)^(J+1) := by
          rw [← pow_mul,mul_comm J,pow_mul,pow_succ,one_div,inv_pow]
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hs J)) (by norm_num)

theorem shell (hν : IsFreeBoundaryState betaChi ν) (hN : 0 < N) (Λ : Finset Site) (k : ℕ) :
    ∑ i ∈ Λ, (if i ∈ box (2^k*N) then (1:ℝ) else 0) * twoPoint ν i ≤
      4^k * (slidingConstant * boxSum ν N) := by
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  have hi : Λ.filter (· ∈ box (2^k*N)) ⊆ box (2^k*N) :=
    fun _ h => (Finset.mem_filter.mp h).2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun i _ _ => twoPoint_nonneg hν i)).trans ?_
  have hh := boxSum_scale hν hN (show N ≤ 2^k*N from Nat.le_mul_of_pos_left _ (by positivity))
  rw [div_le_iff₀ (by positivity)] at hh
  push_cast at hh
  refine hh.trans_eq ?_
  rw [mul_pow,← pow_mul,mul_comm k,pow_mul]
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
