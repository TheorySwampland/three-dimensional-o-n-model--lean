module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Draw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign

/-! Group both assignments by the number of legs sent to the first
copy. Once the positive count is fixed, neutrality determines the
negative count on both copies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Replica (tags)
open Replica.Probe (assign)

variable {I : Type} (b : ℕ → ℝ) {p n : List I}

theorem total_eq (a c : ℕ) (hn : n.length = p.length + a + c) :
    total b p n a c =
      ∑ i ∈ Finset.range (p.length + 1), (p.length.choose i : ℝ) *
        n.length.choose (i+a) * b (i+a) * b (p.length+c-i) := by
  rw [total, sum_tags_lengths p (fun i j => ∑ τ,
    draw b (i+a) (tags true (assign n τ)).length * draw b (j+c) (tags false (assign n τ)).length)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp := Finset.mem_range.mp hi
  rw [sum_tags_lengths n (fun j k => draw b (i+a) j * draw b (p.length-i+c) k)]
  rw [Finset.sum_eq_single_of_mem (i+a) (Finset.mem_range.mpr (by omega))]
  · rw [show n.length - (i+a) = p.length-i+c by omega, draw_self, draw_self,
      show p.length-i+c = p.length+c-i by omega]
    ac_rfl
  · intro j _ hj
    rw [draw_of_ne b hj.symm, zero_mul, mul_zero]

theorem total_same (hn : n.length = p.length + 2) :
    total b p n 2 0 + total b p n 0 2 = same b p.length := by
  rw [total_eq b 2 0 hn, total_eq b 0 2 hn, hn]
  rfl

theorem total_different (hn : n.length = p.length + 2) :
    2 * total b p n 1 1 = different b p.length := by
  rw [total_eq b 1 1 hn, hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
