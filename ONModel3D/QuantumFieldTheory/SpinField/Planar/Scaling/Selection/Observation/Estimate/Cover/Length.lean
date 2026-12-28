module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pattern
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The divergence term gains the shell radius. The centered boundary
term has a uniform bound even at the corners of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset
open Stress.Fixed.Construction.Displacement renaming step → unitStep

variable {a : Spacing} {m M : ℕ} {d : ℤ} {z y : Site}

def length (a : Spacing) (d : ℤ) : Channel → ℝ
  | .inl _ => radius a d
  | .inr _ => 4

theorem length_pos (a : Spacing) (d : ℤ) (c : Channel) : 0 < length a d c := by
  cases c
  · exact lt_of_lt_of_le a.property (le_max_left ..)
  · norm_num [length]

theorem hole_difference (m : ℕ) (h : ‖y-z‖ ≤ 1) :
    |(1 - Contact.cut m y) - (1 - Contact.cut m z)| ≤ 1/(m:ℝ) := by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_))
  · rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans h)
      (Nat.cast_nonneg _)
  · simp

theorem radial_zero (a : Spacing) (j : Fin 3) (z : Site) :
    |radial a (fun _ _ => 0) j z| ≤ a.val * ‖z‖ := by
  rw [radial,sub_zero,abs_mul,abs_of_pos a.property]
  exact mul_le_mul_of_nonneg_left (by simpa [Int.norm_eq_abs] using norm_le_pi_norm z j) a.property.le

theorem step_product (a : Spacing) (m : ℕ) (h : ‖y-z‖ ≤ 1) (j : Fin 3) :
    |((1 - Contact.cut m y) - (1 - Contact.cut m z)) *
      radial a (fun _ _ => 0) j y| ≤ a.val * 3 := by
  have ha : 0 < a.val := a.property
  rcases eq_zero_or_pos m with rfl|hm
  · simp [Contact.cut,ha.le]
  by_cases hy : y ∈ box (2*m+1)
  · have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h₂ := mem_box_norm.mp hy
    push_cast at h₂
    rw [abs_mul]
    refine (mul_le_mul (hole_difference m h) ((radial_zero a j y).trans
      (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂] : ‖y‖ ≤ 3*m) ha.le))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · have hz : z ∉ box (2*m) := by
      intro hz
      apply hy
      rw [mem_box_norm,Nat.cast_add,Nat.cast_one]
      exact (norm_le_norm_add_norm_sub' y z).trans (add_le_add (mem_box_norm.mp hz) h)
    rw [Contact.cut_zero hm (show y ∉ box (2*m) from fun h' =>
      hy (box_le (Nat.le_succ _) h')),Contact.cut_zero hm hz,sub_self,zero_mul,abs_zero]
    positivity

theorem model_bound (hz : z ∈ offsets a m M d) (c : Channel) :
    |model a m c z| ≤ length a d c := by
  rcases c with j|⟨i,j⟩
  · rw [model,term,length,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Contact.cut_le ..))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (Contact.cut_nonneg ..))).trans ?_
    exact (radial_zero a _ _).trans ((offset_bounds hz).1.trans (le_max_right ..))
  have hp : ‖z + unitStep i - z‖ ≤ 1 := by simpa using Contact.axis_norm i
  have hm : ‖z - unitStep i - z‖ ≤ 1 := by
    rw [show z - unitStep i - z = -unitStep i by abel,norm_neg]
    exact Contact.axis_norm i
  have ha : 0 < a.val := a.property
  rw [model,term,length,edge,abs_mul,abs_of_pos (by positivity : 0 < a.val⁻¹ / 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (step_product a m hp j) (step_product a m hm j))) (by positivity)).trans ?_
  field_simp
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
