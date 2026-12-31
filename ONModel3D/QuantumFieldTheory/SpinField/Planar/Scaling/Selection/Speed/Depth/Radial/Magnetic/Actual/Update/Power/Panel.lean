module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Reading

/-! The diagonal finite response is a homogeneous form, as are its
pullback to a signed row and the centered potential increments.
The expansions on all radii share the same ordered index set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Meet.Coefficient (backward)
open Reverse (Row Test)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {q : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)

theorem vary_form (s d : ℕ) :
    Form d (fun H : Layers A => vary hc hq s d (fun _ => H)) := by
  let B := backward (table q hq (box (combine s m))) (kernel (Meet.Terminal.support hc s)) d
  let T := extensive A (combine s m)
  intro I _ v
  refine ⟨fun w => B (fun j => T (v (w j))),fun a => ?_⟩
  change B (fun _ => T (∑ i, a i • v i)) = _
  simp only [map_sum,map_smul]
  refine (B.map_sum (α := fun _ => I) (fun _ j => a j • T (v j))).trans ?_
  exact sum_congr rfl fun w _ => B.map_smul_univ (fun j => a (w j)) (fun j => T (v (w j)))

theorem response_form (s d : ℕ) :
    Form d (fun H : Layers A => response hc hq s d (fun _ => H)) :=
  (vary_form hc hq s d).map (restrict A m s)

theorem potential_form (s d : ℕ) :
    Form (d+1) (fun H : Layers A => potential hc hq s d H) :=
  ((vary_form hc hq s d).next (centralMap A m s) (applyTo A m s)).map
    (((d:ℝ)+1)⁻¹ • LinearMap.id)

theorem raw_form (d : ℕ) : Form (d+1) (Field.raw hc hq d) := by
  have h : Form (d+1) (fun H : Layers A => fun s => potential hc hq s d H) := by
    intro I _ v
    choose L hL using fun s => potential_form hc hq s d v
    refine ⟨fun w s => L s w,fun a => ?_⟩
    funext s
    refine (hL s a).trans ?_
    rw [Finset.sum_apply]
    rfl
  exact h.map Field.increment

theorem source_form (z : Letters A) (d : ℕ) : Form (d+1) (Field.source hc hq z d) :=
  (raw_form hc hq d).map (center z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
