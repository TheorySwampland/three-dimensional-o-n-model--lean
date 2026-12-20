module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! For the two averages of continuity/quenched.md, lines 82–88,
a translated cube of side equal to the difference of the two side
lengths is common to the two sums. Only the outer layers contribute. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Periodic (cube cube_card)

private theorem abs_sum_sub_of_subset {A S : Finset Site} (hs : S ⊆ A)
    {f : Site → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |(∑ x ∈ A, f x) - ∑ x ∈ S, f x| ≤ ((A.card : ℝ) - S.card) * B := by
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B (fun x _ => hf x)).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]

theorem abs_cube_shift_le {r k : ℕ} (hr : r ≤ k) {z : Site} (hz : z ∈ cube r)
    {f : Site → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |((cube k).card : ℝ)⁻¹ * (∑ x ∈ cube k, f (z+x)) -
      ((cube k).card : ℝ)⁻¹ * (∑ x ∈ cube k, f x)| ≤
      6 * B * ((isingDyadicSide r : ℝ) / isingDyadicSide k) := by
  let m := isingDyadicSide r
  let M := isingDyadicSide k
  have hm : m ≤ M := by
    unfold m M
    rw [isingDyadicSide_eq, isingDyadicSide_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hr 2)
  let S : Finset Site := Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) (↑(M-m) : ℤ)
  have hc : S.card = (M-m)^3 := by
    simp only [S, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS : S ⊆ cube k := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    change x i ∈ Finset.Ico (0 : ℤ) (M : ℤ)
    rw [Finset.mem_Ico]
    omega
  have hT : move z S ⊆ cube k := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change z + x ∈ cube k
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    have zi : 0 ≤ z i ∧ z i < (m : ℤ) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
    change (z+x) i ∈ Finset.Ico (0 : ℤ) (M : ℤ)
    rw [Finset.mem_Ico, Pi.add_apply]
    omega
  have hb := (abs_nonneg _).trans (hf 0)
  have hd : ((cube k).card : ℝ) - (S.card : ℝ) ≤ 3 * m * (M : ℝ)^2 := by
    rw [cube_card, hc, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hm]
    change (M : ℝ)^3 - ((M : ℝ) - m)^3 ≤ _
    have hl : (m : ℝ) ≤ M := Nat.cast_le.mpr hm
    have hp : 0 ≤ 3 * (M : ℝ) - m := by linarith [Nat.cast_nonneg (α := ℝ) M]
    linarith only [mul_nonneg (sq_nonneg (m : ℝ)) hp]
  have ha := abs_sum_sub_of_subset hS (f := fun x => f (z+x)) (fun _ => hf _)
  have ht := abs_sum_sub_of_subset hT hf
  rw [move, Finset.sum_map, Finset.card_map, abs_sub_comm] at ht
  have hd' := mul_le_mul_of_nonneg_right hd hb
  have he := (abs_sub_le _ _ _).trans (add_le_add (ha.trans hd') (ht.trans hd'))
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((cube k).card : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [cube_card, Nat.cast_pow]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (isingDyadicSide_pos _)
  change ((M : ℝ)^3)⁻¹ * _ = 6 * B * ((m : ℝ) / M)
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
