module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Sparse

/-! Use the sparse layer heights as distance levels around a compact
separator. One extra layer keeps the scale positive for an empty list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical
open Current.Lattice.Layer (cubeSize cubeSize_pos cubeSize_mul height height_bounds)

theorem levels (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ (r : Spacing) (u : Fin N → ℝ), (∀ j, r.val < u j ∧ u j + 4*r.val < t) ∧
      ∀ i j, i ≠ j → 10*r.val ≤ |u i - u j| := by
  let r := cubeSize t (N+1)
  have hr : 0 < r := cubeSize_pos ht (Nat.succ_pos _)
  have hs : 30*r ≤ t := by
    have hp : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by simp
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 30*r) hp).trans_eq
      (cubeSize_mul (t := t) (Nat.succ_pos _))
  refine ⟨⟨r,hr⟩,fun j => height t (N+1) j.castSucc,fun j => ?_,fun i j hij => ?_⟩
  · obtain ⟨hl,hu⟩ := height_bounds ht j.castSucc
    change height t _ j.castSucc + 10*r ≤ _ at hu
    change r < _ ∧ _ + 4*r < t
    constructor <;> linarith only [hs,hl,hu,hr,ht]
  have ha : (1 : ℤ) ≤ |(i.val : ℤ) - j.val| :=
    Int.one_le_abs (by exact sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from
      fun e => hij (Fin.ext e))))
  have hb : (1 : ℝ) ≤ |(i.val : ℝ) - j.val| := by exact_mod_cast ha
  change 10*r ≤ |(t/3 + 10*r*i.val) - (t/3 + 10*r*j.val)|
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 10*r)]
  exact le_mul_of_one_le_right (by positivity) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid
