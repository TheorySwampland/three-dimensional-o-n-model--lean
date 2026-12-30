module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the lattice block well inside the first positive shell.
Even after rounding to integers the outer shell has a fixed clearance
from the second endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Filter
open Thermal.Reheat (distance distance_top distance_limit)
open scoped Topology

variable {a : ℕ → Spacing} {M b L u κ : ℝ} {q n : ℕ}

structure Radii (a : Spacing) (b u : ℝ) (N R W n : ℕ) : Prop where
  first : u^2*R ≤ N
  second : (N:ℝ) ≤ 2*u^2*R
  block : 1 ≤ R
  shell : 8 ≤ W
  inside : 4*R+1 ≤ W
  gap : a.val * (16*((1024^n*W:ℕ):ℝ)) < b

theorem radii (ha : Vanishing a) (hM : 0 < M) (hL : 0 < L) (hκ : 0 < κ) (hu : 0 < u)
    (hg : 32*L = M*b) (hc : 8*κ*M ≤ u^2) (hq : 2 ≤ q) (hn : ((1024^n*q:ℕ):ℝ) ≤ L)
    {F : ℕ → Prop} (hF : ∀ᶠ R in atTop, F R) :
    ∀ᶠ j in atTop, ∃ R : ℕ, F R ∧
      Radii (a j) b u (distance (a j) κ) R (q*distance (a j) M⁻¹) n := by
  let r := (3*κ)/(4*u^2)
  have hr : 0 < r := by unfold r; positivity
  have hs : u^2*r = 3*κ/4 := by unfold r; field_simp
  have ht := distance_limit ha hr
  have h₁ := (ht.const_mul (u^2)).eventually_lt (distance_limit ha hκ) (by linarith only [hs,hκ])
  have h₂ := (distance_limit ha hκ).eventually_lt (ht.const_mul (2*u^2)) (by linarith only [hs,hκ])
  have hw := distance_limit ha (inv_pos.mpr hM)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hi : 4*r + 0 < (q:ℝ)*M⁻¹ := by
    rw [add_zero,← div_eq_mul_inv,lt_div_iff₀ hM]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg u)
    rw [show u^2 * (4*r*M) = 3*κ*M by linarith only [congrArg (· * M) hs]]
    linarith only [hc,mul_le_mul_of_nonneg_left hq' (sq_nonneg u),
      mul_pos hκ hM]
  have h₃ := ((ht.const_mul 4).add ha).eventually_lt (hw.const_mul (q:ℝ)) hi
  have hsp : 16*((1024^n*q:ℕ):ℝ) * M⁻¹ < b := by
    rw [← div_eq_mul_inv,div_lt_iff₀ hM]
    linarith only [hn,hg,hL]
  have h₄ := (hw.const_mul (16*((1024^n*q:ℕ):ℝ))).eventually_lt_const hsp
  have hj := distance_top ha hr
  filter_upwards [hj.eventually hF,hj.eventually_ge_atTop 2,h₁,h₂,h₃,h₄]
    with j hf hR ha₁ ha₂ ha₃ ha₄
  let R := distance (a j) r
  have hp : 0 < (a j).val := (a j).property
  have hi' : 4*R+1 ≤ q*distance (a j) M⁻¹ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_left _ hp
    unfold R
    linarith only [ha₃]
  refine ⟨R,hf,⟨?_,?_,by omega,by omega,hi',?_⟩⟩
  · apply le_of_mul_le_mul_left _ hp
    unfold R
    linarith only [ha₁]
  · apply le_of_mul_le_mul_left _ hp
    unfold R
    linarith only [ha₂]
  push_cast at ha₄ ⊢
  linarith only [ha₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
