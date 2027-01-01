module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common input box, translated origin and radius all obey one
exponential cutoff in comparison depth. -/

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

open Real

def budget (m N : ℕ) := 1 + 12*width m + (N*4+1)*3

theorem extent_le (m N : ℕ) (hj : 1 ≤ j) :
    (Survey.extentBox m j:ℝ) ≤ exp (budget m N * (j:ℝ)) := by
  have hp : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have h₁ := add_one_le_exp (1 + 11*(width m:ℝ))
  have h₂ := add_one_le_exp (width m)
  have h₃ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+11*(width m:ℝ) by positivity)
  have h₄ : 1+11*(width m:ℝ) + j*(width m:ℝ) ≤ budget m N * (j:ℝ) := by
    have hn := mul_nonneg (show 0 ≤ (((N:ℝ)*4+1)*3) by positivity) (Nat.cast_nonneg (α := ℝ) j)
    unfold budget
    push_cast
    linarith only [h₃,hn]
  refine le_trans ?_ (exp_le_exp.mpr h₄)
  rw [exp_add,exp_natCast_mul,Survey.extentBox]
  push_cast
  exact mul_le_mul (by linarith only [h₁]) (pow_le_pow_left₀ (by positivity)
    (by linarith only [h₂]) _) (by positivity) (exp_pos _).le

theorem bound (h : Fits m N j d) (hj : 1 ≤ j) :
    (reach m (j^N) d:ℝ) ≤ exp (budget m N * (j:ℝ)) := by
  refine le_trans ?_ (extent_le m N hj)
  apply Nat.cast_le.mpr
  have hh := (Room.scale (m := m) (j := j^N) (d := d)).1
  have he := Nat.le_mul_of_pos_right (reach m (j^N) d) (Block.width_pos (cell m (j^N) d))
  refine (show reach m (j^N) d ≤ d by omega).trans (h.2.2.trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

theorem window_le (m N : ℕ) (hj : 1 ≤ j) :
    box (Survey.extentBox m j) ⊆ box ⌈exp (budget m N * (j:ℝ))⌉₊ :=
  Critical.Cut.box_subset (Nat.cast_le.mp ((extent_le m N hj).trans (Nat.le_ceil _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
