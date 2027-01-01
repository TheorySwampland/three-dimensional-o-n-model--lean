module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the weighted response at a single site uniformly over arbitrary finite volumes. -/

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

open NonGaussian.Threshold (twoPoint_nonneg boxSum_pos)
open Critical (mem_box_norm slidingConstant slidingConstant_pos)

theorem rows (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hN : 0 < N) (Λ : Finset Site) :
    ∑ i ∈ Λ, decay N i * twoPoint ν i ≤ 16 * (slidingConstant * boxSum ν N) := by
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, ∀ i ∈ Λ, i ∈ box (2^J*N) := by
    obtain ⟨m,hm⟩ := (Set.finite_range fun i : ↥Λ => ‖i.val‖).bddAbove
    obtain ⟨J,hJ⟩ := exists_nat_ge m
    refine ⟨J,fun i hi => mem_box_norm.mpr ((hm ⟨⟨i,hi⟩,rfl⟩).trans
      (hJ.trans (Nat.cast_le.mpr ?_)))⟩
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hN)
  let I := Finset.range (J+1)
  let c (k : ℕ) (i : Site) : ℝ := if i ∈ box (2^k*N) then 1 else 0
  have hgeo : ∑ k ∈ I, (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : 0 ≤ (1/2:ℝ)^(J+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith only [this]
  calc
    _ ≤ ∑ i ∈ Λ, (8 * ∑ k ∈ I, (1/8:ℝ)^k * c k i) * twoPoint ν i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (layer hN J (hJ i hi))
        (twoPoint_nonneg hν i)
    _ = 8 * ∑ k ∈ I, (1/8:ℝ)^k * ∑ i ∈ Λ, c k i * twoPoint ν i := by
      simp_rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ ≤ 8 * ∑ k ∈ I, (1/8:ℝ)^k * (4^k * (slidingConstant * boxSum ν N)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (shell hν hN Λ k) (by positivity)) (by norm_num)
    _ = (8 * ∑ k ∈ I, (1/2:ℝ)^k) * (slidingConstant * boxSum ν N) := by
      rw [mul_assoc 8,Finset.sum_mul]
      refine congrArg (fun t : ℝ => 8*t) (Finset.sum_congr rfl fun k _ => ?_)
      rw [← mul_assoc,← mul_pow,show (1/8:ℝ)*4=1/2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hgeo])
      (mul_nonneg slidingConstant_pos.le (boxSum_pos hν _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
