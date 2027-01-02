module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
import Mathlib.Tactic.Linarith

/-! Bound the number of input items and the expense of the padded exterior cap independently of its translation. The two padded diagrams have equal amplitudes, so moving the pad costs at most the available charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network Critical
open WordJet (Direction)
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book Leg placeLeg affine)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {g : Sphere}
    {c : Option (Fin F.ends.count)} {j : ℕ} {z : Point 2}

open Network.Flow (Fit pad expense)
open Network.Flow.Room (Ample Margins capSize)
open Graph.Exterior.Charge (scene hull region index)
open Real (exp log)

def fee (F : Frame κ) := max 4 (Flow.Room.coreFee F.ratio.val F.ends.unit.val (capSize F))

theorem count (F : Frame κ) (c : Option (Fin F.ends.count)) (g : Sphere) (j : ℕ) :
    (scene F c g j).1 ≤ capSize F + 1 := by
  cases c with
  | none => exact (Flow.card_ring g j).trans (Nat.le_add_left 1 _)
  | some i =>
    exact Nat.add_le_add (Flow.Room.inner_size F i) (Flow.card_ring _ j)

theorem basic (hf : Fit F) (c : Option (Fin F.ends.count)) (g : Sphere) (j : ℕ) :
    expense F.ratio.val (pad (scene F c g j) g).2 ≤ fee F + j*9 := by
  cases c with
  | none =>
    have h := Flow.Room.line_out F.ratio_ge g j
    have hx := (h.outward_pad Flow.vacant g rfl le_rfl h.le).size
    rw [Flow.Joint.Density.Annulus.vacant_join] at hx
    change expense F.ratio.val (pad (Flow.ring g j) g).2 ≤
      expense F.ratio.val (pad Flow.vacant g).2 + (2+j*9) at hx
    refine hx.trans ?_
    linarith only [Flow.Room.vacant_size F.ratio.val g,
      show 4 ≤ fee F from le_max_left ..]
  | some i =>
    have h := (Flow.Room.fits_inner hf i).cluster hf (Flow.Room.inner_size F i) g
    have hx := (Flow.Room.core_loss (s := Flow.resize F.ratio g) h F.ratio_ge rfl rfl j).size
    change _ ≤ (0:ℝ) + (Flow.Room.coreFee F.ratio.val F.ends.unit.val (capSize F) + j*9) at hx
    rw [zero_add] at hx
    exact hx.trans (add_le_add (le_max_right ..) le_rfl)

theorem cost (hf : Fit F) (c : Option (Fin F.ends.count)) (g : Sphere) (j : ℕ) :
    expense F.ratio.val (scene F c g j).2 ≤ fee F + j*9 + 1 :=
  (Flow.Room.pad_loss _ g _).size.trans (add_le_add (basic hf c g j) le_rfl)

theorem retarget {w : Flow.Family} {p q : Sphere}
    (h : Flow.Room.Charge F F.bound 1 (pad w p) (pad w q)) :
    expense F.ratio.val (pad w p).2 ≤ expense F.ratio.val (pad w q).2 + F.bound := by
  have hm : F.diagram.amp (pad w p) = F.diagram.amp (pad w q) := by
    change F.cost^(w.1+1) * Flow.markPrice F.ratio.val^Flow.count (pad w p).2 =
      F.cost^(w.1+1) * Flow.markPrice F.ratio.val^Flow.count (pad w q).2
    rw [Flow.Room.count_pad,Flow.Room.count_pad]
  rw [Flow.Room.Charge,abs_one,one_mul,hm,mul_comm F.bound,
    mul_le_mul_iff_right₀ (F.diagram.pos _)] at h
  have hd : F.diagram.size (pad w p) - F.diagram.size (pad w q) ≤ F.bound :=
    (le_max_right _ _).trans (((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)).trans h)
  exact sub_le_iff_le_add'.mp hd

theorem budget (a : Ample F N F.bound) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hn : (scene F c Frame.unit j).1 ≠ 0) (hy : z ∈ Charge.region F N c j) :
    let p := hull F N c j z
    expense F.ratio.val (pad p.1 p.2).2 ≤ fee F + j*9 + F.bound :=
  (retarget ((Charge.prepared a hf hp c j).price hn z hy)).trans
    (add_le_add (basic hf c Frame.unit j) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport
end
