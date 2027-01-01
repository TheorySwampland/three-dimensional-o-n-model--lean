module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtree containment and sibling separation for any retained
cut. Direct children need no separate estimate for descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Network.Diagram (first last size BranchInside)
open Network.Diagram.Forest (subtree children)
variable {v w : Branch (Contact.form t)}

theorem band_inside (h : Room m (j^N) (span R t j i 0))
    (hA : 32 ≤ F.protect) (hR : 64 ≤ R.val * F.protect)
    (hv : BranchInside F.protect F.ratio.val (scene t) v (.inr i)) :
    band t j v ⊆ ↑(core m N R t j i 0) := by
  intro y hy
  have hp : 0 < F.protect := by linarith only [hA]
  have hs := Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i 0
  have hd : scale F.ratio.val (scene t) i 0 / F.protect ≤
      3/32 * (R.val * scale F.ratio.val (scene t) i 0) := by
    rw [div_le_iff₀ hp]
    linarith only [hs,mul_le_mul_of_nonneg_right hR hs.le]
  refine inside h ((dist_triangle _ (Diagram.center (scene t) (first v)) _).trans
    (le_trans ?_ hd))
  let z := Diagram.center (scene t) (first v)
  have he : dist z ((scene t).2 i).1 ≤ radius (z-((scene t).2 i).1) := by
    rw [dist_eq_norm]
    exact Collision.norm_le_radius _
  exact (add_le_add (le_trans hy (mul_le_mul_of_nonneg_right (by linarith : 5 ≤ F.protect)
    (Diagram.positive F.ratio.property (scene t) (last v)).le)) he).trans
      ((add_comm _ _).le.trans hv.le)

theorem child (h : Room m (j^N) (span R t j i 0))
    (hA : 32 ≤ F.protect) (hR : 64 ≤ R.val * F.protect)
    (hB : F.protect^2 < F.ratio.val)
    (hv : v ∈ children F.protect F.ratio.val (scene t) univ (some (.inr i)))
    (hw : w ∈ subtree F.protect F.ratio.val (scene t) univ v) :
    band t j w ⊆ ↑(core m N R t j i 0) := by
  apply band_inside h hA hR
  have hi := Diagram.Forest.child_inside hv
  rcases (Diagram.Forest.mem_subtree.mp hw).2 with rfl | hh
  · exact hi
  exact hh.trans (by linarith only [hA]) hB hi

theorem sibling (hv : Diagram.Valid F.protect F.ratio.val (scene t))
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    {p : Option (Branch (Contact.form t))}
    (hi : v ∈ children F.protect F.ratio.val (scene t) univ p)
    (hj : w ∈ children F.protect F.ratio.val (scene t) univ p) (hvw : v ≠ w) :
    Disjoint (band t j v) (band t j w) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hd := Diagram.Forest.sibling_margin hv (by linarith only [hA]) hB hi hj hvw hA hA
  apply hd.not_ge
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  rw [← dist_eq_norm]
  have ht := dist_triangle (Diagram.center (scene t) (first v)) (chart t j x)
    (Diagram.center (scene t) (first w))
  rw [dist_comm _ (chart t j x)] at ht
  change dist _ _ ≤ _ at hx hy
  linarith only [ht,hx,hy,Diagram.positive F.ratio.property (scene t) (last v),
    Diagram.positive F.ratio.property (scene t) (last w)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
