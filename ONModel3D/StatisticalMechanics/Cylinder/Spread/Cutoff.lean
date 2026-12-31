module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic

/-! A compactly supported test equal to the original function on the short cube.
Only sites within three short sides can contribute a gradient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open Stiffness.Twist (flat flat_nonneg flat_le_one flat_eq_one flat_eq_zero flat_step vec)

variable {L : ℕ+} {z : Site}

private theorem flat_zero (hz : z ∉ box (2*L.val)) : flat L.val z = 0 := by
  have ht := lt_of_not_ge (mt mem_box_norm.mpr hz)
  push_cast at ht
  exact flat_eq_zero L.pos ht.le

def cutoff (L : ℕ+) (F : Site → ℝ) : Site →₀ ℝ :=
  Finsupp.onFinset (box (2*L.val)) (fun z => flat L.val z * F z)
    (fun _ h => by_contra fun hz => h (by rw [flat_zero hz,zero_mul]))

theorem cutoff_eq (F : Site → ℝ) (hz : z ∈ box L.val) : cutoff L F z = F z := by
  rw [cutoff,Finsupp.onFinset_apply,flat_eq_one L.pos (mem_box_norm.mp hz),one_mul]

theorem support (L : ℕ+) (F : Site → ℝ) (z : Site) (i : Fin 3)
    (h : cutoff L F z ≠ cutoff L F (z + Pi.single i 1)) : z ∈ box (3*L.val) := by
  by_contra hn
  have outside {n : ℕ} (hk : n ≤ 3*L.val) : z ∉ box n :=
    fun hh => hn (mem_box_norm.mpr ((mem_box_norm.mp hh).trans (Nat.cast_le.mpr hk)))
  have hz : z ∉ box (2*L.val) := outside (by omega)
  have hw : z + Pi.single i 1 ∉ box (2*L.val) := by
    intro hh
    have ht := (PhaseDiagram.Pressure.step_mem_box_succ hh i).2
    rw [add_sub_cancel_right] at ht
    exact outside (n := 2*L.val + 1) (by have := L.pos; omega) ht
  exact h (by simp only [cutoff,Finsupp.onFinset_apply,flat_zero hz,flat_zero hw,zero_mul])

private theorem step_cost (L : ℕ+) (F : Site → ℝ) (z : Site) (i : Fin 3) :
    (cutoff L F z - cutoff L F (z + Pi.single i 1))^2 ≤
      2 * (F z - F (z + Pi.single i 1))^2 + 2 / (L.val:ℝ)^2 * F z ^ 2 := by
  let y := z + Pi.single i 1
  have hp : |flat L.val z - flat L.val y| ≤ 1 / L.val := by
    rw [abs_sub_comm]
    simpa only [vec,ite_true,y] using flat_step L.pos (i,i) z
  have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,div_pow,one_pow] at hq
  have ht := pow_le_pow_left₀ (flat_nonneg L.val y) (flat_le_one L.val y) 2
  rw [one_pow] at ht
  have he : cutoff L F z - cutoff L F y =
      flat L.val y * (F z - F y) + (flat L.val z - flat L.val y) * F z := by
    simp only [cutoff,Finsupp.onFinset_apply]
    ring
  rw [he]
  refine (add_sq_le ..).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hq (sq_nonneg _))) (by norm_num)).trans_eq ?_
  ring

theorem cutoff_cost (L : ℕ+) (F : Site → ℝ) :
    (∑ z ∈ box (3*L.val), ∑ i : Fin 3, (cutoff L F z - cutoff L F (z + Pi.single i 1))^2) ≤
    2 * (∑ z ∈ box (3*L.val), ∑ i : Fin 3, (F z - F (z + Pi.single i 1))^2) +
      6 / (L.val:ℝ)^2 * ∑ z ∈ box (3*L.val), F z ^ 2 := by
  refine (sum_le_sum fun z _ => sum_le_sum fun i _ => step_cost L F z i).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
end
