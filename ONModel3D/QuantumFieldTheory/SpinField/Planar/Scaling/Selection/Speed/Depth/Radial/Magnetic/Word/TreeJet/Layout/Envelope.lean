module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Template
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each branch has a common envelope for all its own reports. The
outer template rows are included even when the branch is cut. -/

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

def band (t : F.Tone) (j : ℕ) (v : Branch (Contact.form t)) : Set Site :=
  {x | dist (chart t j x) (Diagram.center (scene t) (first v)) ≤
    5 * size F.ratio.val (scene t) (last v)}

theorem scale_le (hk : k < (Contact.form t).2.2 i + 1) :
    scale F.ratio.val (scene t) i k ≤ size F.ratio.val (scene t) (last (.inr i)) :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ F.period_gt.le) (Nat.le_of_lt_succ hk))
    ((scene t).2 i).2.property.le

theorem band_cover (hR : R.val ≤ 1) (hk : k < (Contact.form t).2.2 i + 1)
    (h : Room m (j^N) (span R t j i k)) : ↑(cover m N R t j i k) ⊆ band t j (.inr i) := by
  intro x hx
  have hu := (covered h hx).trans (mul_le_of_le_one_left
    (Magnetic.Word.Geometry.scale_pos F.ratio.property _ _ _).le hR)
  exact (hu.trans (scale_le hk)).trans (le_mul_of_one_le_left
    (Diagram.positive F.ratio.property (scene t) _).le (by norm_num))

theorem band_leg (hρ : ρ.val ≤ 1) (hb : b.unit.val ≤ 1) {l : Diagram.Leg (Contact.form t)}
    (h : Room m (j^N) (diameter ρ (point b t j (.inl l)))) :
    ↑(field m N ρ j (point b t j (.inl l))) ⊆ band t j (.inl l) := by
  intro x hx
  have hu := (site_radius (u := .inl l) (by trivial) hb h hx).trans (mul_le_of_le_one_left
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) _).le hρ)
  exact hu.trans (le_mul_of_one_le_left ((scene t).1 l).2.1.property.le (by norm_num))

theorem band_template (hρ : ρ.val ≤ 1) (hb : b.unit.val ≤ 1) {y : Point 2} {c : Fin 2}
    (hu : Allowed (.inr (i,k,y,c) : Cut.Atom (Contact.form t)))
    (h : Room m (j^N) (diameter ρ (point b t j (.inr (i,k,y,c))))) :
    ↑(field m N ρ j (point b t j (.inr (i,k,y,c)))) ⊆ band t j (.inr i) := by
  intro x hx
  have hs := Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i k
  have he := (site_radius hu hb h hx).trans (mul_le_of_le_one_left hs.le hρ)
  rw [loc,unit] at he
  refine (dist_triangle _ (((scene t).2 i).1 + scale F.ratio.val (scene t) i k • y)
    ((scene t).2 i).1).trans ?_
  rw [dist_eq_norm (_ + _) _,add_sub_cancel_left]
  have hp := (Collision.norm_le_radius _).trans (Stress.Geometry.radius_smul hs.le y).le
  linarith only [he,hp,mul_le_mul_of_nonneg_left (show radius y ≤ 4 from hu.2) hs.le,
    scale_le (show k < (Contact.form t).2.2 i + 1 from hu.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
