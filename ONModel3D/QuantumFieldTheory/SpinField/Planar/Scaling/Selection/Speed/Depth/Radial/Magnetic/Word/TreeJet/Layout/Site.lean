module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Aperture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projection distances at a thick report are paid in the actual
short unit, preserving arbitrary prescribed separation margins. -/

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

open Magnetic.Word.Geometry (Apart)

theorem sensor_width (b : Book κ) (j : ℕ) (ρ : Spacing) (hu : Allowed u) :
    (Signal.step F j).val * diameter ρ (point b t j u) ≤
      ρ.val * Short.size b.unit F.ratio.val (scene t) u := by
  have ht : 0 < Short.size b.unit F.ratio.val (scene t) u :=
    by rw [← Short.size_eq b.unit F.ratio.property (scene t) u]; exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  have ha : 0 < (Signal.step F j).val := (Signal.step F j).property
  refine (mul_le_mul_of_nonneg_left (diameter_le ..) ha.le).trans ?_
  rw [mul_left_comm,point_size _ _ hu]
  refine mul_le_mul_of_nonneg_left ?_ ρ.property.le
  rw [mul_comm,← le_div_iff₀ ha]
  exact Nat.floor_le (div_pos ht ha).le

theorem site_close (hu : Allowed u)
    (h : Room m (j^N) (diameter ρ (point b t j u)))
    (hx : x ∈ field m N ρ j (point b t j u)) :
    dist (chart t j x) (loc F.ratio.val (scene t) u) ≤
      ρ.val * Short.size b.unit F.ratio.val (scene t) u := by
  refine (dist_triangle _ (chart t j (point b t j u).1) _).trans ?_
  rw [chart_dist]
  have ha : 0 < (Signal.step F j).val := (Signal.step F j).property
  have he := mul_le_mul_of_nonneg_left (h.limit hx) ha.le
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.minimum) ha.le
  rw [Nat.cast_ofNat] at hn
  refine (add_le_add he (point_error b j hu)).trans ?_
  rw [← mul_div_assoc]
  linarith only [hn,sensor_width b j ρ hu,ha]

theorem field_apart {v : Cut.Atom (Contact.form t)} {ε : ℝ}
    (hu : Allowed u) (hv : Allowed v)
    (h : Room m (j^N) (diameter ρ (point b t j u)))
    (h' : Room m (j^N) (diameter ρ (point b t j v)))
    (hs : Apart F.ratio.val ε (scene t) u v)
    (hb : b.unit.val ≤ 1) (hρ : 2 * ρ.val ≤ ε) :
    Disjoint (field m N ρ j (point b t j u)) (field m N ρ j (point b t j v)) := by
  refine disjoint_left.mpr fun y hy hz => ?_
  have h₁ := (site_close hu h hy).trans (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 ρ.property.le)
  have h₂ := (site_close hv h' hz).trans (mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) v).2 ρ.property.le)
  have hn := mul_le_mul_of_nonneg_right hρ (add_nonneg
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) u).le
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) v).le)
  apply hs.not_ge
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  rw [← dist_eq_norm]
  rw [dist_comm] at h₁
  linarith only [hn,h₁,h₂,dist_triangle (loc F.ratio.val (scene t) u) (chart t j y)
    (loc F.ratio.val (scene t) v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
