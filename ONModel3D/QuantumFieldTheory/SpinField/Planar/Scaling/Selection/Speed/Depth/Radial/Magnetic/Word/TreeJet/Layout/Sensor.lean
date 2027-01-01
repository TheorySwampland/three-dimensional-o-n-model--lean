module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Margin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Surround an ordinary final reading with a thicker report. The
second aperture is chosen uniformly in units of the original mark. -/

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

def diameter (ρ : Spacing) (a : Signal.Mark) := ⌊ρ.val * a.2.1⌋₊

def sensor (m N : ℕ) (ρ : Spacing) (j : ℕ) (a : Signal.Mark) :=
  report m (j^N) (diameter ρ a) a.1

def field (m N : ℕ) (ρ : Spacing) (j : ℕ) (a : Signal.Mark) :=
  outer m (j^N) (diameter ρ a) a.1

def central (m N : ℕ) (ρ : Spacing) (j : ℕ) (a : Signal.Mark) :=
  inner m (j^N) (diameter ρ a) a.1

def old (K : Channel (width m) A) (g j : ℕ) (a : Signal.Mark) :=
  let Y := Survey.shell m g (thickness 4 j) a
  Meet.Erase.inputs K Y.2 Y.1

theorem diameter_le (ρ : Spacing) (a : Signal.Mark) :
    (diameter ρ a : ℝ) ≤ ρ.val * a.2.1 :=
  Nat.floor_le (mul_nonneg ρ.property.le (Nat.cast_nonneg _))

theorem diameter_pos (h : Room m (j^N) (diameter ρ a)) :
    64 ≤ ρ.val * a.2.1 :=
  (show (64:ℝ) ≤ diameter ρ a by exact_mod_cast h.minimum).trans (diameter_le ..)

theorem surround (h : Room m (j^N) (diameter ρ a))
    (hc : Meet.Mixing.Interior K) (hg : 32 ≤ g * ρ.val)
    (ha : width m * (g * thickness 4 j) ≤ a.2.1) :
    old K g j a ⊆ central m N ρ j a := by
  have hg₀ : 0 < (g:ℝ) := pos_of_mul_pos_left (by linarith only [hg] : 0 < g*ρ.val) ρ.property.le
  intro y hy
  refine h.within ?_
  have hd := Survey.input_distance hc (Nat.cast_pos.mp hg₀) (Room.positive j) ha hy h.base
  have hs := mul_le_mul_of_nonneg_left hd ρ.property.le
  have ht := mul_le_mul_of_nonneg_right hg (norm_nonneg (y-a.1))
  have hu : ρ.val * a.2.1 < (diameter ρ a:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hs,ht,hu,diameter_pos h]

def point (b : Book κ) (t : F.Tone) (j : ℕ) :=
  Short.mark b.unit (Signal.step F j) F.period F.ratio.val (scene t)

theorem point_size (b : Book κ) (j : ℕ) (hu : Allowed u) :
    (point b t j u).2.1 =
      ⌊Short.size b.unit F.ratio.val (scene t) u / (Signal.step F j).val⌋₊ := by
  rw [point,Short.mark_eq _ _ _ _ hu,Short.size_eq]

theorem point_error (b : Book κ) (j : ℕ) (hu : Allowed u) :
    dist (chart t j (point b t j u).1) (loc F.ratio.val (scene t) u) ≤
      (Signal.step F j).val := by
  rw [point,Short.mark_eq _ _ _ _ hu]
  exact chart_error t j _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
