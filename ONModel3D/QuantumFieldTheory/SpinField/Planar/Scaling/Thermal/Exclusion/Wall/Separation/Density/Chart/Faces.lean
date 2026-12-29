module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Graph

/-! Each of the six coordinate faces is a constant graph after swapping
its normal axis with the first axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Equator
open scoped Matrix

def planeAt (i : Fin 3) (h : ℤ) : Prior.Sheet.Graph 1 where
  frame := Matrix.of fun a j => if Equiv.swap 0 i a = j then 1 else 0
  orthogonal := by
    ext a b
    simp [Matrix.mul_apply,Matrix.one_apply]
  height := fun _ _ => h
  lipschitz := by
    intro u v u' v'
    rw [sub_self,abs_zero,one_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem on_plane {i : Fin 3} {h : ℤ} {x : Site} (hx : x i = h) :
    (planeAt i h).Near 1 x := by
  simp [Prior.Sheet.Graph.Near,Prior.Sheet.Graph.coordinate,planeAt,hx]

theorem faces {J : Finset Site} {r : ℤ}
    (h : ∀ x ∈ J, ∃ i : Fin 3, x i = r ∨ x i = -r) : Prior.Sheet.Covered 6 1 J := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let g : Fin 3 ⊕ Fin 3 → Prior.Sheet.Graph 1 :=
    Sum.elim (fun i => planeAt i r) (fun i => planeAt i (-r))
  refine ⟨fun j => g (e.symm j),fun x hx => ?_⟩
  obtain ⟨i,hi | hi⟩ := h x hx
  · refine ⟨e (.inl i),?_⟩
    simp only [Equiv.symm_apply_apply]
    exact on_plane hi
  refine ⟨e (.inr i),?_⟩
  simp only [Equiv.symm_apply_apply]
  exact on_plane hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
