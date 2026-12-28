module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Pressure

/-! On real activities the ordered analytic branch is exactly the real
pressure, independently of the insertion order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm

open Finset
open scoped Classical

variable {I : Type*} {G : Gas I} {s : Finset I} {w a : I → ℝ} {rank : I → ℕ}

theorem cast_partition (G : Gas I) (a : I → ℝ) (s : Finset I) :
    G.partition (fun i => (a i : ℂ)) s = ((G.partition a s : ℝ) : ℂ) := by
  simp only [Gas.partition,Complex.ofReal_sum,Complex.ofReal_prod]

theorem agreement (hr : Set.InjOn rank ↑s) (h : G.Small a w s) :
    value G rank (fun i => (a i : ℂ)) s = (G.pressure a s : ℂ) := by
  induction s using Finset.induction_on_max_value rank with
  | empty => simp [value,Gas.pressure,G.empty]
  | insert i s hi hl ih =>
    have hs := h.restrict (subset_insert i s)
    have hj := hr.mono (show (s : Set I) ⊆ ↑(insert i s) from subset_insert _ _)
    have hu (j) (hx : j ∈ s) : rank j < rank i :=
      lt_of_le_of_ne (hl j hx) fun he => hi ((hr (mem_insert_of_mem hx) (mem_insert_self _ _) he) ▸ hx)
    rw [step hi hu,ih hj hs,cast_partition,cast_partition,← Complex.ofReal_div,
      ← Complex.ofReal_log (div_pos h.positive hs.positive).le,← Complex.ofReal_add,
      Real.log_div h.nonzero hs.nonzero, Gas.pressure, Gas.pressure, sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
