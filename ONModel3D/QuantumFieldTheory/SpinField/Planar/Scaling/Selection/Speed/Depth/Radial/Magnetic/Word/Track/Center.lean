module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.History

/-! The complete coarse report over a padded cell is a translated one-step block kernel with no erased entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

def locate (a : Cell) (h : ℕ) : ↥(box (a.cost h)) ≃ ↥(a.rim h) :=
  Finset.equivMap (Equiv.addLeft a.z).toEmbedding _

def code (A : Type) (a : Cell) (h : ℕ) : Word A (a.cost h) ≃ (↥(a.rim h) → A) :=
  (locate a h).arrowCongr (Equiv.refl A)

def report : Kernel (↥S → A) (↥(a.rim h) → A) where
  mass y := (K.block (a.rim h) (project hs y)).mass
  nonneg y o := ((K.block (a.rim h) (project hs y)).positive o).le
  one y := (K.block (a.rim h) (project hs y)).total

include hc in
theorem equivalent (y : Site → A) (v : Word A (a.cost h)) :
    (report hs).mass (fun i => y i.val) (code A a h v) =
      ∏ i : ↥(box (a.cost h)), (Survey.rooted hc 0 y (a.z+i.val)).mass (v i) := by
  have hb : (report hs).mass (fun i => y i.val) (code A a h v) =
      ∏ j : ↥(a.rim h), (Survey.rooted hc 0 y j.val).mass (code A a h v j) := rfl
  rw [hb,← Equiv.prod_comp (locate a h)]
  refine prod_congr rfl fun i _ => ?_
  rw [show code A a h v (locate a h i) = v i from congrArg v ((locate a h).symm_apply_apply i)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
