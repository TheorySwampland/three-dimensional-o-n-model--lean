module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pairing

/-! Opening the existing cuts and the new arm in this order gives the observed marked recurrence at every level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Letter.Period.Magnetic.Short (lens lens_val)
open Slot (Room Placement ValidLocal Local shrinkBy)
open QFTInfra.Foundation (radius)

variable {F L} {r : J} {w : Family} {u γ : ℝ} {η : Wide}

variable {b D} {O : Family} {V : Space J →ₗ[J] J} {R : Family → J}

def localState (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (u : ℝ) (w : Local F u) := b.state L D F w.val

omit [Fintype κ] in
theorem enters (h : Room F u η γ) (hw : ValidLocal F u w) (n : ℕ) :
    ValidLocal F u (enter F n w) := by
  cases n with
  | zero => exact hw
  | succ n => exact Slot.valid_arm h.fit h.upper hw h.lower n

theorem level (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (h : Room F u η γ)
    (hw : ValidLocal F u w) (n : ℕ) :
    b.state L D F (enter F n w) = (panel F L D hd).level n (b.state L D F w) := by
  cases n with
  | zero => rfl
  | succ n => exact arm he hd hc h.fit h.upper hw n

theorem pairing (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (h : Room F u η γ)
    (hr : b.Printed L D F R) (hO : Remote F O) (hv : b.Socket L D (F := F) O V) :
    Pairing (panel F L D hd) R (b.localState L D F u) O V := by
  intro w n
  have hw := enters h w.property n
  rw [b.state_eq L D hr (hO.join h.fit h.upper hw) (Slot.tuned_join F hO.tuned hw.2.1),
    b.socket_read L D h.fit h.upper hO hw hv,level he hd hc h w.property]
  rfl

theorem high (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (h : Room F u η γ)
    (p : Placement F u) (hr : b.Printed L D F R) (i : Fin F.ends.count) :
    Pairing (panel F L D hd) R (b.localState L D F u) (F.topWord i Frame.unit.2)
      (view L (F.topWord i Frame.unit.2)) :=
  pairing he hd hc h hr (top_remote h.fit p i)
    (b.socket_plain L D h.fit (top_remote h.fit p i) (F.topWord_plain _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
