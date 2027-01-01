module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Encode

/-! Change all sine inputs of a finite product by separate bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Atlas.Column
open Filter Finset MeasureTheory
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Function Initial

variable {n : ℕ} {D : Spacing} {θ : Wide}

private theorem split_update {A B : Type} (Y : Fin n → A × B) (i : Fin n) (a : A) (b : B) :
    (fun j => (update Y i (a,b) j).1) = update (fun j => (Y j).1) i a ∧
    (fun j => (update Y i (a,b) j).2) = update (fun j => (Y j).2) i b := by
  constructor <;> funext j <;> by_cases h : j = i <;> simp [h]

theorem matches_extend {f : (Fin n → Mass F u) → ℝ}
    {g : (Fin n → Mass (charge F D) u) → ℝ} (hf : Separate f)
    (hg : Separate (F := charge F D) g)
    (hp : ∀ x : Fin n → Local F u, (∀ i, Plain (x i).val) →
      f (fun i => point η (x i)) = g (fun i => point (F := charge F D) θ (x i)))
    (x : Fin n → Mass F u) (y : Fin n → Mass (charge F D) u)
    (h : ∀ i, Matches η D θ (x i) (y i)) : f x = g y := by
  let A := {w : Local F u // Plain w.val}
  let _ : Nonempty A :=
    ⟨⟨⟨Placement.empty,Placement.valid_empty F u⟩,fun i => Fin.elim0 i⟩⟩
  apply sub_eq_zero.mp
  refine replace_all (A := A) (B := Mass F u × Mass (charge F D) u)
    (f := fun z => f (fun i => (z i).1) - g (fun i => (z i).2))
    (P := fun r => r = 0) (v := fun i => (x i,y i))
    (w := fun _ w => (point η w.val,point (F := charge F D) θ w.val))
    ?_ (fun z => sub_eq_zero.mpr (hp (fun i => (z i).val) (fun i => (z i).property)))
  intro Y i hi
  obtain ⟨L,hL⟩ := hf (fun j => (Y j).1) i
  obtain ⟨R,hR⟩ := hg (fun j => (Y j).2) i
  simp only [sub_eq_zero,split_update,hL,hR] at hi ⊢
  exact h i L R (fun w hw => hi ⟨w,hw⟩)

def boxes (B : Placement.Layout F u u n) (D : Spacing) : Placement.Layout (charge F D) u u n :=
  ⟨B.center,B.scale,B.small,B.period,B.inside,B.apart⟩

theorem matches_product (B : Placement.Layout F u u n) (ha : 1 ≤ F.protect) (hu : u < 1/2)
    (x : Fin n → Mass F u) (y : Fin n → Mass (charge F D) u)
    (h : ∀ i, Matches η D θ (x i) (y i)) :
    Matches η D θ (B.product η ha hu x) ((boxes B D).product θ ha hu y) := by
  intro L R hp
  refine matches_extend (f := fun z => N.eval _ (B.product η ha hu z) L)
    (g := fun z => N.eval _ ((boxes B D).product θ ha hu z) R)
    (fun z i => product_tested B η ha hu z i L)
    (fun z i => product_tested (boxes B D) θ ha hu z i R) ?_ x y h
  intro w hw
  rw [B.product_point,(boxes B D).product_point θ ha hu w]
  apply hp (B.assemble w)
  apply Initial.Window.stack_plain
  intro i j
  change (Placement.shift (B.center i) (Item.scale (B.scale i) ((w i).val.2 j))).marks = 0
  rw [Placement.marks_shift,Item.marks_scale,hw i j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
