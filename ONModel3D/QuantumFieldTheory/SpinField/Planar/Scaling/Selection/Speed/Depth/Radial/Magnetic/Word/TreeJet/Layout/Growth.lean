module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Stop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coarse layer can accommodate any fixed power of the comparison
depth without losing the square root clearance at the finest scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Filter Real
open scoped Topology
local notation "b" => (width m:ℝ)
theorem third_room (N : ℕ) (hb : 1 < b) (D g : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ r : ℝ, b ^ (-(j:ℝ)/3) ≤ r →
      2 * Nat.sqrt (D*width m^j) * (width m * (g*thickness 4 (j^N))) ≤ ⌊b^j*r⌋₊ := by
  have hb' := zero_lt_one.trans hb
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one (N*8)
    (rpow_nonneg hb'.le (-1/3)) (rpow_lt_one_of_one_lt_of_neg hb (by norm_num))).const_mul
      (4*(D:ℝ)*(b*g:ℝ)^2)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1,hh.eventually (gt_mem_nhds zero_lt_one)] with j hj hj' r hr
  have hs : (Nat.sqrt (D*width m^j):ℝ)^2 ≤ (D:ℝ)*b^j :=
    by exact_mod_cast Nat.sqrt_le' (D*width m^j)
  let V := (4*(D:ℝ)*(b*g:ℝ)^2)*(j:ℝ)^(N*8)
  have he : V ≤ b^((1/3:ℝ)*j) := by
    rw [← mul_assoc,← rpow_mul_natCast hb'.le,neg_div,neg_mul,rpow_neg hb'.le,
      ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hj'
    exact hj'.le
  refine Nat.le_floor ?_
  rw [thickness,max_eq_right (one_le_pow₀ hj)]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ((Nat.sqrt (D*width m^j):ℝ)^2) * (4*(b*g:ℝ)^2*(j:ℝ)^(N*8)) := by rw [pow_mul]; ring
    _ ≤ ((D:ℝ)*b^j) * (4*(b*g:ℝ)^2*(j:ℝ)^(N*8)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = V*b^j := by unfold V; ring
    _ ≤ b^((1/3:ℝ)*j)*b^j := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      rw [← rpow_natCast,← rpow_add hb',← rpow_add hb',← rpow_mul_natCast hb'.le]
      congr 1
      ring

theorem third_fit {N D g : ℕ} (hb : 1 < b) (hD : 0 < D) (hg' : 0 < g)
    (h : 2 * Nat.sqrt (D*width m^j) * (width m * (g*thickness 4 (j^N))) ≤ d) :
    width m * (g*thickness 4 (j^N)) ≤ d ∧
      2 * Nat.sqrt (D*width m^j) ≤
        width m ^ (stop m g (thickness 4 (j^N)) d+1) := by
  have hb₀ : 1 < width m := by exact_mod_cast hb
  have hb₁ := Nat.zero_lt_one.trans hb₀
  have hh : 0 < thickness 4 (j^N) := pow_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) _
  have hs := Nat.sqrt_pos.mpr (Nat.mul_pos hD (pow_pos hb₁ j))
  have hi := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) hs)).trans h
  refine ⟨hi,?_⟩
  have hf := (Survey.dimensions hb₀ hg' hh hi).2
  rw [pow_succ,mul_assoc] at hf
  exact (lt_of_mul_lt_mul_right (h.trans_lt hf) (Nat.zero_le _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
