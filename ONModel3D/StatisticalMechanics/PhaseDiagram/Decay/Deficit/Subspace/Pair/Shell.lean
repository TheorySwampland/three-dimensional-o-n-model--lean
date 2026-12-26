module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Input

/-! A square-sum estimate on one dyadic shell with its scale dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {η C : ℝ} {R d : ℕ} {S : Finset Site} {x : Site} {L : Site → Site → ℝ}

def expense (R : ℕ) (η C : ℝ) (d : ℕ) : ℝ := (C * gain R η d)^2 / (d:ℝ)^3

theorem expense_nonneg : 0 ≤ expense R η C d := by unfold expense; positivity

theorem expense_double (hη : 0 < η) (hC : 0 < C) (d : ℕ) :
    expense R η C (2*d) ≤ expense R η C d / 2 := by
  have hh : gain R η (2*d) ≤ 2 * gain R η d := by
    unfold gain
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 1-2*η ≤ 1)).trans_eq (Real.rpow_one _)
  unfold expense
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC.le gain_nonneg)
    (mul_le_mul_of_nonneg_left hh hC.le) 2) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow (2:ℝ) _ 3, div_mul_eq_div_div]
  ring

theorem shell_card (hd : 1 ≤ d) (hS : ∀ y ∈ S, radius (y-x) < 2*d) :
    (#S:ℝ) ≤ 125 * (d:ℝ)^3 := by
  have hh : S.image (fun y => y-x) ⊆ box (2*d) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact radius_le.mp (hS y hy).le
  have ht := card_le_card hh
  rw [card_image_of_injective _ (show Function.Injective (fun y => y-x) from sub_left_injective), Product.card_box] at ht
  have hn : #S ≤ (5*d)^3 := ht.trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.cast_le.mpr hn).trans_eq ?_
  push_cast
  ring

theorem Pairing.shell (h : Pairing S R η C L) (hx : x ∈ S) (hd : 1 ≤ d) :
    ∑ y ∈ S with d ≤ radius (y-x) ∧ radius (y-x) < 2*d, L x y ^ 2 ≤
      125 * expense R η C d := by
  let V := S.filter (fun y => d ≤ radius (y-x) ∧ radius (y-x) < 2*d)
  have hc : (#V:ℝ) ≤ 125*(d:ℝ)^3 := shell_card (x := x) hd
    (fun y hy => (mem_filter.mp hy).2.2)
  have hp (y) (hy : y ∈ V) : L x y ^ 2 ≤ (C * gain R η d / (d:ℝ)^3)^2 :=
    pow_le_pow_left₀ (h.nonneg _ _) (h.point x hx y (mem_filter.mp hy).1 d hd
      (mem_filter.mp hy).2.1) _
  refine (sum_le_sum hp).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq ?_
  unfold expense
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
