module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Length

/-! Specialize the common scheme budget to one elementary cut. The
lengths and signed masses depend only on the two lists in the book,
so no retained graph has to contain a nonempty chain. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Network
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ : Type} {b : Book κ} {l : ℕ} {H : ℝ}

private abbrev single : Diagram.Shape := (0,⟨1,fun _ => 0⟩)

theorem length_front (hb : ∀ s, (b.scheme s).Bounded l H) (z : κ) :
    (∀ w : (b.inner z).support, w.val.val.length ≤ l) ∧
      ∑ w : (b.inner z).support, |b.inner z w.val| ≤ H := by
  let i : Diagram.Chain single := 0
  have he := TreeJet.Replace.budget (β := Cut.Key single κ)
    (fun w : (b.inner z).support => b.inner z w.val)
    (fun w => Cut.points i 0 w.val.val w.val.val.point) ((hb single i 0 (Nat.succ_pos _)).inside z)
  simpa only [Cut.points_card] using he

theorem length_rear (hb : ∀ s, (b.scheme s).Bounded l H) (z : κ) :
    (∀ w : (b.outer z).support, w.val.val.length ≤ l) ∧
      ∑ w : (b.outer z).support, |b.outer z w.val * (w.val.val.scale b.base)⁻¹| ≤ H := by
  let i : Diagram.Chain single := 0
  have he := TreeJet.Replace.budget (β := Cut.Key single κ)
    (fun w : (b.outer z).support => b.outer z w.val * (w.val.val.scale b.base)⁻¹)
    (fun w => Cut.points i 0 w.val.val w.val.val.outer) ((hb single i 0 (Nat.succ_pos _)).outside z)
  simpa only [Cut.points_card] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
