module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Crop


/-! A permutation realizes a translated observation on the inner box. Away from it only injectivity matters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N} {hs : s ≤ N}
    {b : X → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

private theorem shuffle {I Y : Type} {f g : I → Y} (hf : Function.Injective f)
    (hg : Function.Injective g) (D : Finset I) :
    ∃ e : Equiv.Perm Y, ∀ i ∈ D, e (f i) = g i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a D ha ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (f a)) (g a)),fun i hi => ?_⟩
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hi with rfl|hi
    · exact Equiv.swap_apply_left _ _
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hne (hf (e.injective h)))
      (fun h => hne (hg ((he i hi).symm.trans h))),he i hi]

def Fits (u : Site) (s : ℕ) (e : Equiv.Perm ↥(box N)) :=
  ∀ i : ↥(box N), i.val ∈ box s → (e i).val = u+i.val

theorem exists_fits (h : τ u (box s) ⊆ box N) (hs : s ≤ N) :
    ∃ e : Equiv.Perm ↥(box N), Fits u s e := by
  let f (i : ↥(box s)) : ↥(box N) := ⟨i.val,box_subset hs i.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun i : ↥(box N) => i.val) he)
  obtain ⟨e,he⟩ := shuffle hf (atSite_inj h) univ
  exact ⟨e,fun i hi => congrArg Subtype.val (he ⟨i.val,hi⟩ (mem_univ _))⟩

def turn (X : Type) (e : Equiv.Perm ↥(box N)) : Equiv.Perm (Word X N) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := funext fun _ => congrArg x (e.apply_symm_apply _)
  right_inv x := funext fun _ => congrArg x (e.symm_apply_apply _)

variable {e : Equiv.Perm ↥(box N)}

theorem Fits.extract_eq (he : Fits u s e) (h : τ u (box s) ⊆ box N) (hs : s ≤ N)
    (x : Word X N) :
    extract hs (turn X e x) = crop h x :=
  funext fun i => congrArg x (Subtype.ext (he ⟨i.val,box_subset hs i.property⟩ i.property))

theorem Fits.crop_eq (he : Fits u s e) (h : τ u (box s) ⊆ box N) (hs : s ≤ N)
    (x : Word X N) :
    crop h ((turn X e).symm x) = extract hs x := by
  rw [← he.extract_eq h hs,Equiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
