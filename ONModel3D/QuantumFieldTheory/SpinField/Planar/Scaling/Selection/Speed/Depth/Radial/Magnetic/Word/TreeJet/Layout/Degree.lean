module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One polynomial degree and a linear depth bound cover all the
stopped reports, independent of the drawing. -/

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

theorem ring_card (p : Site) (H : ℕ) : (ring p H).card ≤ (2*H+1)^3 := by
  rw [← StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  exact card_image_le.trans (card_le_card sdiff_subset)

theorem thickness_eq (N : ℕ) (hj : 1 ≤ j) : thickness 4 (j^N) = j^(N*4) := by
  rw [thickness,max_eq_right (one_le_pow₀ hj),pow_mul]

namespace Fits

variable (h : Fits m N j d) (hN : 1 ≤ N) (hj : 25*width m ≤ j)
include h hN hj

theorem degree :
    j^3 ≤ reach m (j^N) d ∧ 2*reach m (j^N) d + 1 ≤ j^(N*4+1) := by
  obtain ⟨h₁,h₂⟩ := h.1.size
  have hw := h.1.base
  have hp : 1 ≤ j := by omega
  rw [thickness_eq N hp] at h₁ h₂
  refine ⟨(Nat.pow_le_pow_right hp (show 3 ≤ N*4 by omega)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 12) |>.trans h₁),?_⟩
  rw [pow_succ,mul_comm _ j]
  have he := Nat.mul_le_mul_right (j^(N*4)) hj
  have hh : 25*width m*j^(N*4) = 2*(12*width m*j^(N*4))+width m*j^(N*4) := by ring
  omega

theorem card (p : Site) : (report m (j^N) d p).2.card ≤ j^((N*4+1)*3) := by
  rw [pow_mul]
  exact (ring_card ..).trans (Nat.pow_le_pow_left (h.degree hN hj).2 _)

theorem depth_le : depth m (j^N) d + 1 ≤ j := by
  have hb := h.1.base
  have hp : 1 ≤ j := by omega
  have hc := h.1.bounds.1
  rw [cell,width_extent,thickness_eq N hp] at hc
  have he : width m ≤ 32 * j^(N*4) :=
    (show width m ≤ j by omega).trans ((le_self_pow₀ hp (by omega : N*4 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)))
  by_contra! hn
  have ha := Nat.pow_lt_pow_right hb hn
  have hd := h.2.2
  rw [mul_comm (width m)] at hd
  exact ha.not_ge (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ he).trans (hc.trans hd)) (Block.width_pos _))

end Fits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
