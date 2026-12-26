module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel

/-! Both kinds of positive insertion see a single repeated negative
window. Removing either insertion gives exactly j+k+1 choices, all
with the same residual word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision
open List (replicate)

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

theorem word_table (μ : FieldLaw 2) (ha : Valid A) (hf : Window f) (j k : ℕ) :
    word μ A f j k = table μ (replicate j ⟨A 0, ha 0⟩ ++ replicate k ⟨f, hf⟩)
      (replicate (j+k) ⟨A 1, ha 1⟩) := by
  simp only [word, table, List.map_append, List.map_replicate]

private theorem remove (hm : RegularLaw μ) (x y : Label) (P : List Label) (m : ℕ) :
    ‖table μ (x::P) (replicate (m+1) y)‖ ≤
      ((m+1 : ℕ) : ℝ) * (‖table μ [x] [y]‖ * ‖table μ P (replicate m y)‖) := by
  simp only [hm.stable.norm_eq]
  simpa only [Removal.mark_replicate, Nat.add_sub_cancel] using
    hm.stable.remove x P (replicate (m+1) y)

variable (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
include hm ha hf

theorem word_left (j k : ℕ) :
    ‖word μ A f (j+1) k‖ ≤ ((j+k+1 : ℕ) : ℝ) *
      (price μ (A 0) (A 1) * ‖word μ A f j k‖) := by
  rw [word_table μ ha hf, word_table μ ha hf, List.replicate_succ, List.cons_append, Nat.succ_add]
  exact remove hm _ _ _ _

theorem word_right (j k : ℕ) :
    ‖word μ A f j (k+1)‖ ≤ ((j+k+1 : ℕ) : ℝ) *
      (price μ f (A 1) * ‖word μ A f j k‖) := by
  rw [word_table μ ha hf, word_table μ ha hf, List.replicate_succ,
    hm.stable.symmetric.perm List.perm_middle (List.Perm.refl _)]
  exact remove hm _ _ _ _

theorem word_bound {C : ℝ} (ha' : price μ (A 0) (A 1) ≤ C) (hf' : price μ f (A 1) ≤ C)
    (j k : ℕ) : ‖word μ A f j k‖ ≤ ((j+k).factorial : ℝ) * C ^ (j+k) := by
  rw [word_table μ ha hf]
  have hc : 0 ≤ C := (norm_nonneg _).trans ha'
  have he := hm.stable.bound (replicate j ⟨A 0, ha 0⟩ ++ replicate k ⟨f, hf⟩)
    (replicate (j+k) ⟨A 1, ha 1⟩) hc (by
      intro x hx y hy
      rw [List.eq_of_mem_replicate hy]
      refine (Complex.re_le_norm _).trans ?_
      rcases List.mem_append.mp hx with hx | hx <;> rw [List.eq_of_mem_replicate hx]
      · exact ha'
      · exact hf')
  simpa only [List.length_append, List.length_replicate] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
