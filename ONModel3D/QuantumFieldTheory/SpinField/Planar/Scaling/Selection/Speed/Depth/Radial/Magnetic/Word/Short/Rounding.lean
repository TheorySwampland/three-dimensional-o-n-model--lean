module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Lattice

/-! Keep the common translated lattice and round the separate
short reference distance in units of the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical Network Diagram Cut Magnetic.Word.Geometry
open Finset
open Signal (Simple Mark Part step)
open scoped Classical

variable {s : Shape} {A B : ℝ} {κ : Type} {F : Flow.Frame κ} (τ : Spacing)

def mark (a : Spacing) (b B : ℝ) (x : Data s) : Atom s → Mark
  | .inl i => Signal.mark a b B x (.inl i)
  | .inr p => ((Signal.mark a b B x (.inr p)).1,
      (Signal.mark (Identify.leg_mesh a τ) b B x (.inr p)).2.1,
      (Signal.mark a b B x (.inr p)).2.2)

def code (a : Spacing) (b B : ℝ) (x : Data s) (w : Multiset (Atom s)) : List Mark :=
  w.toList.map (mark τ a b B x)

theorem mark_eq (a : Spacing) (t : F.Tone) (u : Atom (Contact.form t)) (h : Allowed u) :
    mark τ a F.period F.ratio.val (scene t) u =
      (Collision.cell a (Signal.place F.ratio.val (scene t) u),
       ⌊(label τ F.ratio.val F.ratio.property (scene t) u).2.1.val / a.val⌋₊,
       color (scene t) u) := by
  cases u with
  | inl i => exact Signal.mark_eq a t _ h
  | inr p =>
    rw [mark,Signal.mark_eq a t _ h,Signal.mark_eq (Identify.leg_mesh a τ) t _ h]
    have he : unit F.ratio.val (scene t) (.inr p) / (Identify.leg_mesh a τ).val =
        (label τ F.ratio.val F.ratio.property (scene t) (.inr p)).2.1.val / a.val := by
      change unit F.ratio.val (scene t) (.inr p) / (τ.val⁻¹ * a.val) = unit F.ratio.val (scene t) (.inr p) * τ.val / a.val
      rw [div_mul_eq_div_div,div_inv_eq_mul]
    rw [he]

theorem length (a : Spacing) (b B : ℝ) (x : Data s) (w : Multiset (Atom s)) :
    (code τ a b B x w).length = w.card := by
  simp only [code,List.length_map,Multiset.length_toList]

theorem simple_mark (a : Spacing) (b : ℝ) (u : Atom s) :
    Simple fun x : Drawing A B s => mark τ a b B x.val u := by
  cases u with
  | inl i => exact Signal.simple_mark _ _ _
  | inr p =>
    exact Simple.pair (fun y z : Mark => (y.1,z.2.1,y.2.2))
      (Signal.simple_mark a b (.inr p)) (Signal.simple_mark (Identify.leg_mesh a τ) b (.inr p))

theorem simple_code (a : Spacing) (b : ℝ) (w : Multiset (Atom s)) :
    Simple fun x : Drawing A B s => code τ a b B x.val w := by
  unfold code
  induction w.toList with
  | nil => exact Simple.const _
  | cons i w h =>
    simp only [List.map_cons]
    exact Simple.pair List.cons (simple_mark τ a b i) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
