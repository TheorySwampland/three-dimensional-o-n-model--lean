module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Site
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every possible term of the inner and outer templates is on the
appropriate side, including its full auxiliary survey. -/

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

variable {y : Point 2} {c : Fin 2}

theorem site_radius (hu : Allowed u) (hb : b.unit.val ≤ 1)
    (h : Room m (j^N) (diameter ρ (point b t j u)))
    (hx : x ∈ field m N ρ j (point b t j u)) :
    dist (chart t j x) (loc F.ratio.val (scene t) u) ≤
      ρ.val * unit F.ratio.val (scene t) u :=
  (site_close hu h hx).trans (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 ρ.property.le)

theorem inside_template (h : Room m (j^N) (span R t j i k))
    (h' : Room m (j^N) (diameter ρ (point b t j (.inr (i,k,y,c)))))
    (hu : Allowed (.inr (i,k,y,c) : Cut.Atom (Contact.form t))) (hb : b.unit.val ≤ 1)
    (hρ : 64 * ρ.val ≤ R.val) (hy : radius y ≤ R.val / 16) :
    field m N ρ j (point b t j (.inr (i,k,y,c))) ⊆ core m N R t j i k := by
  intro x hx
  refine inside h ?_
  have hs := Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i k
  have he := site_radius hu hb h' hx
  rw [loc,unit] at he
  refine (dist_triangle _ (((scene t).2 i).1 + scale F.ratio.val (scene t) i k • y) _).trans ?_
  rw [dist_eq_norm (_ + _) _,add_sub_cancel_left]
  have hp := (Collision.norm_le_radius _).trans
    (Stress.Geometry.radius_smul hs.le y).le
  linarith only [he,hp,mul_le_mul_of_nonneg_left hy hs.le,
    mul_le_mul_of_nonneg_right hρ hs.le,mul_pos R.property hs]

theorem outside_template (h : Room m (j^N) (span R t j i k))
    (h' : Room m (j^N) (diameter ρ (point b t j (.inr (i,k,y,c)))))
    (hu : Allowed (.inr (i,k,y,c) : Cut.Atom (Contact.form t))) (hb : b.unit.val ≤ 1)
    (hρ : 64 * ρ.val ≤ R.val) (hR : R.val ≤ 1/4) (hy : 1 < radius y) :
    Disjoint (field m N ρ j (point b t j (.inr (i,k,y,c)))) (cover m N R t j i k) := by
  refine disjoint_left.mpr fun x hx hz => ?_
  have hs := Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i k
  have he := site_radius hu hb h' hx
  rw [loc,unit,dist_comm] at he
  have hi := dist_triangle (((scene t).2 i).1 + scale F.ratio.val (scene t) i k • y)
    (chart t j x) ((scene t).2 i).1
  rw [dist_eq_norm (_ + _) ((scene t).2 i).1,add_sub_cancel_left] at hi
  have hp := Collision.Ring.radius_le_two_norm (scale F.ratio.val (scene t) i k • y)
  change radius (scale F.ratio.val (scene t) i k • y) ≤ _ at hp
  rw [Stress.Geometry.radius_smul hs.le] at hp
  linarith only [he,hi,hp,mul_lt_mul_of_pos_left hy hs,
    mul_le_mul_of_nonneg_right hρ hs.le,mul_le_mul_of_nonneg_right hR hs.le,
    covered h hz,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
