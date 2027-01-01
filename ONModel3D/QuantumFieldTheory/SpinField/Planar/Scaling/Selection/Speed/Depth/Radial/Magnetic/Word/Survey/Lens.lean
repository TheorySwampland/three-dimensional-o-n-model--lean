module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sign

/-! The three record tables of the moving comparison are
constructed from the actual marked panel, without any new
conditional probability choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Recovery.Letter
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {b : ℕ}
    (K : Channel b (A × Tag.Bits))
    (Y : Signal.Mark → ℕ × Finset Site) (w : List Signal.Mark)
    (i : Index w) (r : ℝ)

local notation "T" => panel K Y (fun c y => r * Tag.mark c y) w
local notation "V" => sites K Y w
local notation "B" => A × Tag.Bits

def pad (z : Output Y w B i) : Record Y w B :=
  Function.update (fun _ _ => Classical.arbitrary B) i z

omit [Fintype A] in
theorem pad_eq (z : Output Y w B i) : pad Y w i z i = z :=
  Function.update_self ..

theorem pad_margin (z : Output Y w B i) (x : ↥V → B) :
    margin K Y w (pad Y w i z) i x = singleDraw K Y w i z x :=
  congrArg (draw K Y w i x).mass (pad_eq Y w i z)

private theorem filter_same {α : Type} {p : α → Prop} {a b : DecidablePred p}
    (s : Finset α) : @Finset.filter α p a s = @Finset.filter α p b s := by
  rw [Subsingleton.elim a b]

def lens : Panel.Lens T i (Output Y w B i) where
  key o := o i
  point := pad Y w i
  joint := reported K Y w i
  pair := compared K Y w i
  mark b := r * Tag.sign b
  product b := r^2 * Tag.sign b
  located o := by
    change margin K Y w o i = margin K Y w (pad Y w i (o i)) i
    funext x
    exact (pad_margin K Y w i (o i) x).symm
  marked o := by
    funext x
    change margin K Y w o i x * _ = margin K Y w (pad Y w i (o i)) i x * _
    exact congrArg (· * marker K Y (fun c y => r * Tag.mark c y) w i x)
      (pad_margin K Y w i (o i) x).symm
  fiber z x := by
    refine Eq.trans ?_ ((single_slice K Y w i z x).trans (pad_margin K Y w i z x).symm)
    refine sum_congr ?_ fun _ _ => rfl
    exact filter_same _
  mass z x := by
    change ∑ b, reported K Y w i z b x = margin K Y w (pad Y w i z) i x
    exact (reported_sum K Y w i z x).trans (pad_margin K Y w i z x).symm
  signal z x := by
    change ∑ b, r * Tag.sign b * reported K Y w i z b x =
      margin K Y w (pad Y w i z) i x * _
    exact (reported_mark K Y w i r z x).trans (congrArg
      (· * marker K Y (fun c y => r * Tag.mark c y) w i x) (pad_margin K Y w i z x).symm)
  reference := compared_mark K Y w i r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
