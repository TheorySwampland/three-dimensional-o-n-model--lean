module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Fiber

/-! Transport each chosen child, without a new choice at the image.
This construction applies to translations and to signed permutations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

variable {p t : Marked}


theorem marked_eq (hd : p.1 = t.1)
    (h : ∀ X ∈ t.1, pick p.2 X = pick t.2 X) : p = t := by
  obtain ⟨D,a⟩ := p
  obtain ⟨E,b⟩ := t
  change D = E at hd
  subst E
  have he : a = b := by
    funext X
    exact Subtype.ext (by simpa only [pick,dite_eq_left X.property] using h X.val X.property)
  rw [he]

def carry (f : Equiv.Perm Site) (D : Finset (Finset Site)) :=
  D.image fun X => X.image f

theorem unmap (f : Equiv.Perm Site) (X : Finset Site) :
    (X.image f).image f.symm = X := by
  simp [image_image,Function.comp_def]

theorem carry_cancel (f : Equiv.Perm Site) (D : Finset (Finset Site)) :
    carry f.symm (carry f D) = D := by
  simp [carry,image_image,Function.comp_def]

theorem carry_mem (f : Equiv.Perm Site) (hX : X ∈ D) : X.image f ∈ carry f D :=
  mem_image_of_mem _ hX

theorem back_mem (f : Equiv.Perm Site) (hX : X ∈ carry f D) : X.image f.symm ∈ D :=
  carry_cancel f D ▸ carry_mem f.symm hX

def transport (f : Equiv.Perm Site) (v : Mark D) : Mark (carry f D) := fun X =>
  ⟨f (pick v (X.val.image f.symm)),by
    have hx := mem_image_of_mem f (pick_mem v (back_mem f X.property))
    simpa only [image_image,Function.comp_def,Equiv.apply_symm_apply,image_id'] using hx⟩

theorem transported_pick (f : Equiv.Perm Site) (v : Mark D) (hX : X ∈ D) :
    pick (transport f v) (X.image f) = f (pick v X) := by
  rw [pick,dite_eq_left (carry_mem f hX)]
  change f (pick v ((X.image f).image f.symm)) = _
  rw [unmap]

def relabel (f : Equiv.Perm Site) (p : Marked) : Marked :=
  ⟨carry f p.1,transport f p.2⟩

theorem relabel_cancel (f : Equiv.Perm Site) (p : Marked) :
    relabel f.symm (relabel f p) = p := by
  refine marked_eq (carry_cancel f p.1) ?_
  intro X hX
  have h := transported_pick f.symm (transport f p.2) (carry_mem f hX)
  rw [unmap,transported_pick f p.2 hX,Equiv.symm_apply_apply] at h
  exact h

def «renaming» (f : Equiv.Perm Site) : Equiv.Perm Marked where
  toFun := relabel f
  invFun := relabel f.symm
  left_inv := relabel_cancel f
  right_inv := relabel_cancel f.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
