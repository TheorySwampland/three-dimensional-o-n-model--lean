module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Rotation

/-! Use only the two coordinate half-turns which reverse the selected
axis. The closed joint sign space reduces the radial flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

def axial (K : Kernel 2) (Δ : ℝ) (i : Fin 3) : Submodule ℝ (Magnetic K Δ) where
  carrier := {x | x ∈ realSpan K Δ ∧ ∀ a b : Fin 3, a < b → i = a ∨ i = b →
    turn (magneticExtension K) Δ a b (-Real.pi) x = -x}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun {x y} hx hy => ⟨Submodule.add_mem _ hx.1 hy.1,fun a b hab hi => by
    rw [map_add,hx.2 a b hab hi,hy.2 a b hab hi,neg_add]⟩
  smul_mem' := fun r x hx => ⟨Submodule.smul_mem _ r hx.1,fun a b hab hi => by
    rw [map_smul,hx.2 a b hab hi,smul_neg]⟩

theorem axial_closed : IsClosed (axial K Δ i : Set (Magnetic K Δ)) := by
  let S (a b : Fin 3) := {x : Magnetic K Δ | turn (magneticExtension K) Δ a b (-Real.pi) x = -x}
  have he : (axial K Δ i : Set (Magnetic K Δ)) =
      (realSpan K Δ : Set (Magnetic K Δ)) ∩
        ⋂ a : Fin 3, ⋂ b : Fin 3, ⋂ _ : a < b, ⋂ _ : i = a ∨ i = b, S a b := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iInter]
    rfl
  rw [he]
  refine (Submodule.isClosed_topologicalClosure _).inter (isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
  exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_neg

theorem Geometry.axial_stable (h : Geometry K Δ) (i : Fin 3) : Stable (axial K Δ i) := by
  refine ⟨axial_closed,?_⟩
  intro t ht x hx
  refine ⟨h.stable.maps t ht x hx.1,fun a b hab hi => ?_⟩
  rw [turn_flow h.conformal h.bounded ht hab.ne,hx.2 a b hab hi,map_neg]

theorem perpendicular {i k : Fin 3} (hi : i ≠ k) :
    ∃ a b : Fin 3, a < b ∧ (i = a ∨ i = b) ∧ a ≠ k ∧ b ≠ k := by
  revert hi
  fin_cases i <;> fin_cases k <;> decide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
