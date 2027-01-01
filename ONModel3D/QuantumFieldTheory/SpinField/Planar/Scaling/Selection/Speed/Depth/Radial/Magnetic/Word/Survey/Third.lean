module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Admissible

/-! Uniformly dominate the quartic gap, box cutoff and rounding
errors for every reference unit above the one-third threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open Smooth.Grid (point point_snap_dist mesh)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g k H q D j : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)


open Real

theorem third_room (hb : 1 < b) (D g : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ r : ℝ, b ^ (-(j:ℝ)/3) ≤ r →
      2 * Nat.sqrt (D*width m^j) * (width m * (g*thickness 4 j)) ≤ ⌊b^j*r⌋₊ := by
  have hb' := zero_lt_one.trans hb
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 8
    (rpow_nonneg hb'.le (-1/3)) (rpow_lt_one_of_one_lt_of_neg hb (by norm_num))).const_mul
      (4*(D:ℝ)*(b*g:ℝ)^2)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds zero_lt_one)] with j hj hj' r hr
  have hs : (Nat.sqrt (D*width m^j):ℝ)^2 ≤ (D:ℝ)*b^j :=
    by exact_mod_cast Nat.sqrt_le' (D*width m^j)
  let V := (4*(D:ℝ)*(b*g:ℝ)^2)*(j:ℝ)^8
  have he : V ≤ b^((1/3:ℝ)*j) := by
    rw [← mul_assoc,← rpow_mul_natCast hb'.le,neg_div,neg_mul,rpow_neg hb'.le,
      ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hj'
    exact hj'.le
  refine Nat.le_floor ?_
  rw [thickness,max_eq_right hj]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ((Nat.sqrt (D*width m^j):ℝ)^2) * (4*(b*g:ℝ)^2*(j:ℝ)^8) := by ring
    _ ≤ ((D:ℝ)*b^j) * (4*(b*g:ℝ)^2*(j:ℝ)^8) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = V*b^j := by unfold V; ring
    _ ≤ b^((1/3:ℝ)*j)*b^j := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      rw [← rpow_natCast,← rpow_add hb',← rpow_add hb',← rpow_mul_natCast hb'.le]
      congr 1
      ring

theorem third_fit (hb : 1 < b) (hD : 0 < D) (hg' : 0 < g) {r : ℝ}
    (h : 2 * Nat.sqrt (D*width m^j) * (width m * (g*thickness 4 j)) ≤ ⌊b^j*r⌋₊) :
    width m * (g*thickness 4 j) ≤ ⌊b^j*r⌋₊ ∧
      2 * Nat.sqrt (D*width m^j) ≤
        width m ^ (stop m g (thickness 4 j) ⌊b^j*r⌋₊+1) := by
  have hb₀ : 1 < width m := by exact_mod_cast hb
  have hb₁ := Nat.zero_lt_one.trans hb₀
  have hh : 0 < thickness 4 j := pow_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) _
  have hs := Nat.sqrt_pos.mpr (Nat.mul_pos hD (pow_pos hb₁ j))
  have hi := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) hs)).trans h
  refine ⟨hi,?_⟩
  have hf := (dimensions hb₀ hg' hh hi).2
  rw [pow_succ,mul_assoc] at hf
  exact (lt_of_mul_lt_mul_right (h.trans_lt hf) (Nat.zero_le _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
