module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The order of the moment is chosen before the grid ratio. The
strict surplus over the spatial dimension absorbs all enlarged children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {m L : ℕ} {ρ C : ℝ}

theorem exists_order (hρ : ρ < 3) (k : ℕ) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ k ≤ m ∧ 3 < (3-ρ) * (m : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / (3-ρ))
  let m := 2 * (n + k + 1) + 1
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by unfold m; omega)
  refine ⟨m, ⟨n+k+1,rfl⟩, by unfold m; omega, by unfold m; omega, ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ (sub_pos.mpr hρ)).mp (hn.trans_le hnm)

/-- Constants for a grid iteration with radii 3 Lⁿ. -/
structure Scale (m : ℕ) (ρ : ℝ) (L : ℕ) (C : ℝ) : Prop where
  two : 2 ≤ L
  gain : 3 < (3-ρ) * (m : ℝ)
  base : 27^m * 27 ≤ C
  child : 2 * (2 * (m : ℝ))^m * (3 * (L : ℝ))^3 ≤ (L : ℝ)^((3-ρ)*m)
  tuple : 2 * 2^m * ((3 * (L:ℝ))^3)^m ≤ C

theorem exists_scale (hg : 3 < (3-ρ) * (m : ℝ)) :
    ∃ L C, Scale m ρ L C := by
  let e := (3-ρ) * (m : ℝ)
  let K := 2 * (2 * (m : ℝ))^m * 27
  have hK : 0 ≤ K := by unfold K; positivity
  have he : 0 < e - 3 := sub_pos.mpr hg
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (K ^ (e-3)⁻¹))
  have hL' : 1 < L := by exact_mod_cast (le_max_left _ _).trans_lt hL
  have hp : 0 < (L : ℝ) := by positivity
  let T := 2 * 2^m * ((3 * (L:ℝ))^3)^m
  refine ⟨L, max (27^m * 27) T, hL', hg, le_max_left _ _, ?_, le_max_right _ _⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hK _)
    ((le_max_right _ _).trans hL.le) he.le
  rw [Real.rpow_inv_rpow hK he.ne',Real.rpow_sub hp] at h
  have hpow : (L:ℝ)^(3:ℝ) = (L:ℝ)^3 := by
    simp
  rw [hpow, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  unfold K
  ring

theorem Scale.pos (s : Scale m ρ L C) : 0 < C :=
  lt_of_lt_of_le (by positivity) s.base

private theorem tuple_scale {l : ℝ} (hl : 0 < l) :
    l^3 * l^(-ρ) = l^(3-ρ) := by
  have hpow : l^(3:ℝ) = l^3 := by simp
  rw [← hpow, ← Real.rpow_add hl, sub_eq_add_neg]

theorem Scale.step (s : Scale m ρ L C) {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B) :
    (2 * (m : ℝ)) ^ m * ((3 * (L:ℝ))^3 * (C * B * l ^ ((3-ρ)*m))) +
      2 ^ m * (((3 * ((L : ℝ)*l))^3)^m * (B * (l^(-ρ))^m)) ≤
      C * B * ((L : ℝ)*l) ^ ((3-ρ)*m) := by
  let e := (3-ρ) * (m : ℝ)
  have hC := s.pos
  have hc := mul_le_mul_of_nonneg_right s.child (show 0 ≤ C*B*l^e by positivity)
  have ht := mul_le_mul_of_nonneg_right s.tuple (show 0 ≤ B*l^e by positivity)
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) s.two
  have hgain : 0 ≤ e := (by norm_num : (0:ℝ) ≤ 3).trans s.gain.le
  have hb := mul_le_mul_of_nonneg_right (Real.one_le_rpow hL hgain)
    (show 0 ≤ C*B*l^e by positivity)
  have he : l^e = (l^3 * l^(-ρ))^m := by
    unfold e
    rw [Real.rpow_mul_natCast hl.le,tuple_scale hl]
  rw [Real.mul_rpow (by positivity) hl.le]
  have hf : (((3 * ((L : ℝ)*l))^3)^m * (B * (l^(-ρ))^m)) =
      ((3 * (L:ℝ))^3)^m * (B*l^e) := by
    rw [he,mul_pow (l^3), ← mul_assoc 3 (L:ℝ) l,mul_pow (3 * (L:ℝ)),
      mul_pow ((3 * (L:ℝ))^3)]
    ring
  rw [hf]
  dsimp only [e] at hc ht hb ⊢
  linarith only [hc,ht,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
