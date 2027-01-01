module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Transfer
import Mathlib.Tactic.Abel

/-! Follow the compressed orbit by an ordinary finite-depth recursion in the exterior quotient. Both the symmetry defect and the discrepancy are propagated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Cell E I} {A T : ℕ → E →L[ℝ] E} {B x : ℕ → E} {d : E}

theorem shadow (h : Approach C A T B)
    (hp : ∀ v ∈ C.kernel, C.project v ∈ C.kernel)
    (h₀ : d - x 0 ∈ C.kernel)
    (hx : ∀ j, x j - C.project (x j) - C.background ∈ C.kernel)
    (hr : ∀ j, x (j+1) - A j (x j) - B j ∈ C.kernel) (j : ℕ) :
    orbit C A T B d j - x j ∈ C.kernel ∧
      orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel := by
  have he (j : ℕ) (hv : orbit C A T B d j - x j ∈ C.kernel) :
      orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel := by
    have ht := C.kernel.add_mem (hx j) (C.kernel.sub_mem hv (hp _ hv))
    rw [map_sub] at ht
    convert ht using 1
    abel
  induction j with
  | zero => exact ⟨h₀,he 0 h₀⟩
  | succ j ih =>
    have hs := direct_step h j ih.2
    have hh := C.kernel.add_mem (C.kernel.sub_mem hs (hr j))
      (h.null_direct j _ ih.1)
    have hv : orbit C A T B d (j+1) - x (j+1) ∈ C.kernel := by
      rw [map_sub] at hh
      convert hh using 1
      abel
    exact ⟨hv,he _ hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
