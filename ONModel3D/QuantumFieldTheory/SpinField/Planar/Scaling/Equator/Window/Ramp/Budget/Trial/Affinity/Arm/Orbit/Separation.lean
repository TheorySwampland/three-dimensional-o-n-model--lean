module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a single separation factor for all centers, volumes and inner radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate Filter
open scoped Topology

namespace Rotation

theorem exterior_norm {x y : Site} {L : ℕ} (hy : y ∉ move x (box (L - 1))) :
    (L : ℝ) ≤ ‖y - x‖ := by
  by_contra! h
  have hm : y - x ∈ box (L - 1) := by
    rw [Pressure.box_mem_iff]
    intro i
    have hi := (norm_le_pi_norm (y - x) i).trans_lt h
    rw [Int.norm_eq_abs, abs_lt] at hi
    norm_cast at hi
    omega
  exact hy (by simpa only [add_sub_cancel] using (mem_move x _).mpr hm)

theorem separation (ht : Current.BoundedTwist) :
    ∃ γ C : ℝ, ∃ K : ℕ, 1 / 2 < γ ∧ 1 ≤ C ∧ 2 ≤ K ∧
      ∀ (x : Site) (Λ : Finset Site) (r L : ℕ), 1 ≤ r → K * r ≤ L →
        let A := move x (box r)
        let B := Λ \ move x (box (L - 1))
        let d := C * ((r : ℝ) / L) ^ γ
        Disjoint A B ∧ d ≤ 1 / 32 ∧ Angle.UniformCross Λ A B d := by
  obtain ⟨γ, D, M, hγ, hD, _, hp, _⟩ := Thin.power ht
  have hγ' : 0 < γ := by linarith
  let C := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  have hs : Tendsto (fun n : ℕ => C * ((1 : ℝ) / n) ^ γ) atTop (𝓝 0) := by
    have he := ((Real.continuousAt_rpow_const 0 γ (.inr hγ'.le)).tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat).const_mul C
    simpa only [Function.comp_def, Real.zero_rpow hγ'.ne', mul_zero] using he
  obtain ⟨K, hk, hk', hu⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)).and
      (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))))).exists
  refine ⟨γ, C, K, hγ, hC, hk, ?_⟩
  intro x Λ r L hr hL A B d
  have hrl : r < L := by
    have h := (Nat.mul_le_mul_right r hk).trans hL
    omega
  have hK : (K : ℝ) * r ≤ L := by exact_mod_cast hL
  have hm : M * r ≤ L :=
    (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)).trans hK
  have hi (y : Site) (hy : y ∈ A) : ‖y - x‖ ≤ (r : ℝ) := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change ‖x + z - x‖ ≤ _
    rw [add_sub_cancel_left]
    exact Critical.mem_box_norm.mp hz
  have ho (y : Site) (hy : y ∈ B) : (L : ℝ) ≤ ‖y - x‖ :=
    exterior_norm (Finset.mem_sdiff.mp hy).2
  refine ⟨Finset.disjoint_left.mpr fun y ha hb => ?_, ?_,
    (hp r L hr hm x Λ A B hi ho).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · exact (not_le.mpr (Nat.cast_lt.mpr hrl : (r : ℝ) < L)) ((ho _ hb).trans (hi _ ha))
  · have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk₁ : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ?_ hγ'.le) (zero_le_one.trans hC)) hu.le
    rw [div_le_div_iff₀ hl hk₁, one_mul, mul_comm]
    exact hK

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
