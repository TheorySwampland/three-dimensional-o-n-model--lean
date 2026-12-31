module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Band

/-! Locate the consecutive powers retained on each side of a concentric cut by their integer levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Finset

variable {B r R : ℝ} {n : ℕ} {m : ℤ} (hB : 1 < B) (hr : 0 < r) (hR : 0 < R)

theorem of_level_lt (hB : 1 < B) {x y : ℝ} (hy : 0 < y) (h : level B x < level B y) :
    x < y := lt_of_not_ge fun he => h.not_ge (level_mono hB hy he)

include hB hr hR

theorem first_piece (hm : level B r ≤ m) (hn : m < level B r + n)
    (h : m+1 < level B R) :
    r < R ∧ m < level B r + ((below B r R n - 1 : ℕ) : ℤ) := by
  let j := (m - level B r).toNat
  have hj : level B r + (j:ℤ) = m := by unfold j; omega
  have hall : range (j+2) ⊆ (range (n+1)).filter fun i => r*B^i < R := by
    intro i hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),of_level_lt hB hR ?_⟩
    rw [level_step hB hr]
    omega
  have hc : j+2 ≤ below B r R n := by
    simpa only [card_range,below] using card_le_card hall
  exact ⟨of_level_lt hB hR (by omega),by omega⟩

omit hR in
theorem last_piece (hm : level B r ≤ m) (hn : m < level B r + n)
    (h : level B R < m) :
    R < r * B^n ∧ level B r + within B r R n ≤ m := by
  have hb := one_pos.trans hB
  let j := (m - level B r).toNat
  have hj : level B r + (j:ℤ) = m := by unfold j; omega
  have hall : (range (n+1)).filter (fun i => r*B^i ≤ R) ⊆ range j := by
    intro i hi
    have hi' := level_mono hB (mul_pos hr (pow_pos hb _)) (mem_filter.mp hi).2
    rw [level_step hB hr] at hi'
    exact mem_range.mpr (by omega)
  have hc : within B r R n ≤ j := by
    simpa only [card_range,within] using card_le_card hall
  refine ⟨of_level_lt hB (mul_pos hr (pow_pos hb _)) ?_,by omega⟩
  rw [level_step hB hr]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
