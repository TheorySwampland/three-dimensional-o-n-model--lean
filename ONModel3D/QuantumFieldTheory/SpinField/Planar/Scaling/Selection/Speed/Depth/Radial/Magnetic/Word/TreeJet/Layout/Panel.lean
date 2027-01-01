module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supply the depth, volume and input requirements of the finite shell
comparison from the actual placement. -/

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

namespace Placed

variable (h : Placed m N j d p)
include h

theorem room : Room m (j^N) d := h.fits.1

theorem positive : 1 ≤ j := by
  have := h.large
  have := h.room.base
  omega

theorem stop_le : depth m (j^N) d + 1 ≤ j :=
  h.fits.depth_le h.exponent h.large

theorem gap : j^(4*N) ≤ reach m (j^N) d - reach m (j^N) d / 2 := by
  rw [Nat.mul_comm 4 N,← thickness_eq N h.positive]
  exact h.room.gap

theorem card : (report m (j^N) d p).2.card ≤ j^((N*4+1)*3) :=
  h.fits.card h.exponent h.large p

theorem window : outer m (j^N) d p ⊆ box (Survey.extentBox m j) :=
  h.fits.window h.center_le

theorem within (hc : Meet.Mixing.Interior K) :
    inputs K (j^N) d p ⊆ box (Survey.extentBox m j) :=
  fun _ hx => h.window (inputs_sides hc hx).1

theorem parameters {C : ℕ} (hC : budget m N ≤ C) :
    j^3 ≤ reach m (j^N) d ∧ depth m (j^N) d + 1 ≤ C*j ∧
    (reach m (j^N) d:ℝ) ≤ exp (C*(j:ℝ)) ∧
    ‖origin m (j^N) d p‖ ≤ exp (C*(j:ℝ)) ∧
    box (Survey.extentBox m j) ⊆ box ⌈exp (C*(j:ℝ))⌉₊ := by
  have hp : 1 ≤ C := le_trans (by unfold budget; omega) hC
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC)
    (Nat.cast_nonneg (α := ℝ) j))
  exact ⟨(h.fits.degree h.exponent h.large).1,
    h.stop_le.trans (Nat.le_mul_of_pos_left j hp),(bound h.fits h.positive).trans he,
    (h.fits.origin_le h.center_le).trans ((extent_le m N h.positive).trans he),
    (window_le m N h.positive).trans (Critical.Cut.box_subset (Nat.ceil_mono he))⟩

end Placed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
