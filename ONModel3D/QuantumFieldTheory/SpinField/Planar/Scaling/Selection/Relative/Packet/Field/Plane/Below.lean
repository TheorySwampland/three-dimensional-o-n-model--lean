module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Weight.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

/-! A block of exactly t layers and t² sites per layer lies where the triangular cutoff is at least one half. Counting this block controls the whole lower half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

private theorem layer_mass {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t)
    {m : ℤ} (hm : m ∈ Finset.Ioc (-(t:ℤ)) 0) {g : (Fin 2 → ℤ) → ℝ}
    (hs : Summable g) (h : ∀ y, c / ((t:ℝ)+‖m‖+‖y‖)^6 ≤ g y) :
    (t:ℝ)^2 * (c / (3*(t:ℝ))^6) ≤ ∑' y, g y := by
  let D := Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0:ℤ) t
  have hd : D.card = t^2 := by
    rw [Fintype.card_piFinset_const,Int.card_Ico,sub_zero,Int.toNat_natCast]
  have hn : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : ‖m‖ ≤ (t:ℝ) := by
    rw [← Int.norm_cast_real,Real.norm_eq_abs]
    rw [Finset.mem_Ioc] at hm
    exact_mod_cast (abs_le.mpr ⟨hm.1.le,hm.2.trans (Int.natCast_nonneg t)⟩)
  have hb {y} (hy : y ∈ D) : ‖y‖ ≤ (t:ℝ) := by
    refine (pi_norm_le_iff_of_nonneg hn.le).mpr fun i => ?_
    obtain ⟨hi,hj⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
    rw [← Int.norm_cast_real,Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast hi)]
    exact_mod_cast hj.le
  calc
    _ = ∑ _y ∈ D, c / (3*(t:ℝ))^6 := by rw [sum_const,hd,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ ∑ y ∈ D, g y := by
      refine sum_le_sum fun y hy => le_trans ?_ (h y)
      exact div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hn',hb hy]) _)
    _ ≤ _ := hs.sum_le_tsum _ fun y _ => (show 0 ≤ c / ((t:ℝ)+‖m‖+‖y‖)^6
      by positivity).trans (h y)

theorem below {c : ℝ} (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ L : ℕ, 4*t ≤ L →
      ∀ f : ℤ → (Fin 2 → ℤ) → ℝ, (∀ m ≤ 0, Summable (f m)) →
      (∀ m ≤ 0, ∀ y, c / ((t:ℝ)+‖m‖+‖y‖)^6 ≤ f m y) →
      K / (t:ℝ)^3 ≤ ∑ m ∈ (support L).filter (· ≤ 0), weight L m * ∑' y, f m y := by
  refine ⟨c/(2*3^6),by positivity,fun t ht L hL f hs h => ?_⟩
  let I := Finset.Ioc (-(t:ℤ)) 0
  have hn : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hi : I ⊆ (support L).filter (· ≤ 0) := by
    intro m hm
    rw [mem_filter,support,mem_Icc]
    rw [mem_Ioc] at hm
    omega
  have hi' : I.card = t := by rw [Int.card_Ioc,zero_sub,neg_neg,Int.toNat_natCast]
  calc
    _ = ∑ _m ∈ I, (1/2:ℝ) * ((t:ℝ)^2 * (c / (3*(t:ℝ))^6)) := by
      rw [sum_const,hi',nsmul_eq_mul]
      field_simp
    _ ≤ ∑ m ∈ I, weight L m * ∑' y, f m y := by
      refine sum_le_sum fun m hm => ?_
      have hm' := mem_Ioc.mp hm
      exact mul_le_mul (weight_lower ht hL (mem_Icc.mpr ⟨hm'.1.le,hm'.2⟩))
        (layer_mass hc ht hm (hs m hm'.2) (h m hm'.2)) (by positivity) (weight_nonneg _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun m hm _ =>
      mul_nonneg (weight_nonneg _ _) <| tsum_nonneg fun y =>
        (show 0 ≤ c / ((t:ℝ)+‖m‖+‖y‖)^6 by positivity).trans (h m (mem_filter.mp hm).2 y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
