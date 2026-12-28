module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Form
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Restricting a positive form to a finite level
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Positive

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {B : Form W}

@[instance_reducible] def core (h : Positive B) : InnerProductSpace.Core ℝ W where
  inner x y := B x y
  conj_inner_symm x y := h.symm y x
  re_inner_nonneg x := h.nonneg x
  add_left x y z := by rw [map_add,LinearMap.add_apply]
  smul_left x y r := by rw [map_smul,LinearMap.smul_apply]; rfl
  definite _ := h.zero

theorem exists_eigen (h : Positive B) (D : Module.End ℝ W)
    (hd : ∀ x y, B (D x) y = B x (D y)) [FiniteDimensional ℝ W] [Nontrivial W] :
    ∃ (d : ℝ) (x : W), x ≠ 0 ∧ D x = d • x := by
  let _ : InnerProductSpace.Core ℝ W := h.core
  let _ : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore h.core.toCore
  have hs : D.IsSymmetric := hd
  let i : Fin (Module.finrank ℝ W) := ⟨0,Module.finrank_pos⟩
  exact ⟨_,_,(hs.hasEigenvector_eigenvectorBasis rfl i).2,hs.apply_eigenvectorBasis rfl i⟩

theorem restrict (h : Positive B) (V : Submodule ℝ W) :
    Positive (B.compl₁₂ V.subtype V.subtype) := by
  exact ⟨fun x y => h.symm x y,fun x hx => h.pos _ (Subtype.coe_ne_coe.mpr hx)⟩

end Positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
