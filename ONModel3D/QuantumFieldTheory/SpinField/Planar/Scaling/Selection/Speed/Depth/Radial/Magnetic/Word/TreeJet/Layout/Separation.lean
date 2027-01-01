module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Satellite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Site
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rounded physical walls at a common aperture retain their pairwise
distance margin, even for the short normalization points of templates. -/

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

open Magnetic.Word.Geometry (Accurate Apart site)
open Real
variable {δ ε : ℝ} {v : Cut.Atom (Contact.form t)}

def largeWall (ρ : Spacing) (b : Book κ) (T : ℝ) (t : F.Tone)
    (u : Cut.Atom (Contact.form t)) :=
  Wall.radius ρ T (Short.size b.unit F.ratio.val (scene t) u)

theorem largeWall_le (hb : b.unit.val ≤ 1) (ρ : Spacing) (T : ℝ)
    (u : Cut.Atom (Contact.form t)) :
    (spacing T).val * largeWall ρ b T t u ≤ ρ.val * unit F.ratio.val (scene t) u := by
  have hv : 0 < Short.size b.unit F.ratio.val (scene t) u := by
    rw [← Short.size_eq b.unit F.ratio.property]
    exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  change exp (-T) * (⌊ρ.val * (Short.size b.unit F.ratio.val (scene t) u * exp T)⌋₊:ℝ) ≤ _
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine (Nat.floor_le (mul_nonneg ρ.property.le (mul_pos hv (exp_pos _)).le)).trans ?_
  rw [mul_left_comm (exp T),mul_comm _ (exp T)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 (exp_pos _).le) ρ.property.le

theorem satellite_error (hF : F.ratio.val = (B:ℝ))
    (h : Room m (j^N) (diameter ρ (point b t j u))) (hb : b.unit.val ≤ 1) (hu : Allowed u)
    (hc : Accurate R T δ B (scene t) u)
    (ht : δ * unit B (scene t) u ≤ (Signal.step F j).val) :
    dist (position (spacing T) (site R T B (scene t) u)) (loc F.ratio.val (scene t) u) ≤
      ρ.val * unit F.ratio.val (scene t) u := by
  have he := hc.point
  rw [← hF] at he ht
  rw [dist_eq_norm]
  refine (Collision.norm_le_radius _).trans (he.trans ?_)
  have hn := mul_le_mul_of_nonneg_left
    (show (64:ℝ) ≤ diameter ρ (point b t j u) by exact_mod_cast h.minimum)
    (Signal.step F j).property.le
  have hs := (sensor_width b j ρ hu).trans (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 ρ.property.le)
  linarith only [ht,hn,hs,show 0 < (Signal.step F j).val from (Signal.step F j).property]

theorem satellite_apart (hF : F.ratio.val = (B:ℝ)) (hb : b.unit.val ≤ 1)
    (hρ : 64 * ρ.val ≤ ε)
    (h₁ : Room m (j^N) (diameter ρ (point b t j u)))
    (h₂ : Room m (j^N) (diameter ρ (point b t j v)))
    (hu : Allowed u) (hv : Allowed v) (hs : Apart F.ratio.val ε (scene t) u v)
    (h₃ : Accurate R T δ B (scene t) u) (h₄ : Accurate R T δ B (scene t) v)
    (h₅ : δ * unit B (scene t) u ≤ (Signal.step F j).val)
    (h₆ : δ * unit B (scene t) v ≤ (Signal.step F j).val) :
    16 * ((largeWall ρ b T t u:ℝ) + largeWall ρ b T t v) <
      dist (siteAt R T B t u) (siteAt R T B t v) := by
  let p := fun a => position (spacing T) (site R T B (scene t) a)
  let z := loc F.ratio.val (scene t)
  have hi := satellite_error hF h₁ hb hu h₃ h₅
  have hl := satellite_error hF h₂ hb hv h₄ h₆
  have ha := add_pos (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) u)
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) v)
  have hd : ε * (unit F.ratio.val (scene t) u + unit F.ratio.val (scene t) v) <
      2 * dist (z u) (z v) := by
    rw [dist_eq_norm]
    exact hs.trans_le (Collision.Ring.radius_le_two_norm _)
  rw [siteAt,siteAt,dist_sub_right,dist_eq_norm]
  apply (mul_lt_mul_iff_right₀ (spacing T).property).mp
  rw [← position_dist]
  linarith only [hi,hl,hd,mul_le_mul_of_nonneg_right hρ ha.le,
    mul_pos ρ.property ha,largeWall_le hb ρ T u,largeWall_le hb ρ T v,
    dist_triangle (z u) (p u) (z v),dist_triangle (p u) (p v) (z v),dist_comm (p u) (z u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
