module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import Mathlib.Tactic.Linarith

/-! Model title contact by a grid of unit spaced integer sites. Its capacity depends only on the fixed interaction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Stress.Fixed.Construction.Mesh.Height (embed_norm)

def grid (cells : Finset Site) (hH : 0 ≤ H) : Mesh Site where
  cells := cells
  center := embed
  radius := H
  unit := 1/4
  positive := by norm_num
  nonneg := hH
  spaced := by
    intro i _ j _ he
    rw [dist_eq_norm,← map_sub,embed_norm] at he
    ext k
    have hh : ‖(i-j) k‖ < 1 :=
      (norm_le_pi_norm (i-j) k).trans_lt (he.trans_lt (by norm_num))
    rw [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs] at hh
    have ha : |i k-j k| < 1 := by exact_mod_cast hh
    rw [abs_lt] at ha
    omega

theorem grid_contact (cells : Finset Site) (hH : 0 ≤ H) :
    Attach.contact (grid cells hH) = lattice H := by
  have he : (Attach.contact (grid cells hH)).clash = (lattice H).clash := by
    funext i j
    change (dist (embed j) (embed i) ≤ H) = (i = j ∨ ‖i-j‖ ≤ H)
    rw [dist_comm,dist_eq_norm,← map_sub,embed_norm]
    exact propext ⟨Or.inr,fun h => h.elim (by rintro rfl; simpa using hH) id⟩
  have ext (a b : Gas Site) (h : a.clash = b.clash) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact ext _ _ he

def capacity (H : ℝ) : ℕ := ⌈(2*(1+H/(1/4)))^3⌉₊

theorem grid_capacity (cells : Finset Site) (hH : 0 ≤ H) :
    (grid cells hH).Capacity (capacity H) := Nat.le_ceil _

theorem attached_eq (m : ℕ) (hH : 0 ≤ H) (S : Finset (Finset Site)) (M : Finset Site) :
    let J := grid (output m S) hH
    attached m H S M = S.powerset.filter
      (Shield.Frontier.Letter.Attached (J.neighbors S (title m)) (J.hits S (title m) M)) := by
  let J := grid (output m S) hH
  have hs : ∀ X ∈ S, title m X ⊆ J.cells := fun _ hx => subset_output m hx
  rw [attached,← grid_contact (output m S) hH,Attach.mesh_edges hs,Attach.mesh_hits hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
