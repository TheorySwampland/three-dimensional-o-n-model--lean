module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Parallel

/-! A joint test uses each component's own width. Even at unequal widths there is a single derivative identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

namespace Union

variable (D E)

abbrev Reading (W U : Type) [MeasurableSpace W] [MeasurableSpace U] :=
  Wide → Wide → ℕ → Table.Map (W × U)

def split (a b : Wide) (i : ℕ) (w : W × U) :=
  N.product (D.run a i w.1) (N.dirac w.2) + N.product (N.dirac w.1) (E.run b i w.2)

structure TestedPair (T : Reading W U) : Prop where
  scaled : ∀ a b a' b' : Wide,
    η.val ≤ a.val → a.val ≤ a'.val → a'.val ≤ θ.val →
    η.val ≤ b.val → b.val ≤ b'.val → b'.val ≤ θ.val →
    ∀ m (w : W × U), Slot.price F a.val (D.graph w.1) * Slot.price F b.val (E.graph w.2) * T a b m w =
      Slot.price F a'.val (D.graph w.1) * Slot.price F b'.val (E.graph w.2) * T a' b' m w
  velocity : ∀ a b : Wide,
    η.val ≤ a.val → a.val ≤ θ.val → η.val ≤ b.val → b.val ≤ θ.val →
    ∀ m w, (∑ i ∈ range (m+1), N.eval _ (split D E a b i w) (T a b (m-i))) =
      ((m+1:ℕ):ℝ)*T a b (m+1) w

def rate (n : ℕ) (w : W × U) :=
  damp F (D.loss n) (D.graph w.1) * damp F (E.loss n) (E.graph w.2)

variable {T : Reading W U}

theorem level_le (hk : k < n) : (D.level n (k+1)).val ≤ (D.level n k).val :=
  (D.level_step hk).trans_le (sub_le_self _ (D.loss_nonneg _))

theorem step (h : TestedPair D E T) (hk : k < n) (m : ℕ) (w : W × U) :
    rate D E n w * T (D.level n (k+1)) (E.level n (k+1)) m w =
      T (D.level n k) (E.level n k) m w := by
  apply mul_left_cancel₀ (mul_pos (price_pos F (D.level n k).val (D.graph w.1))
    (price_pos F (E.level n k).val (E.graph w.2))).ne'
  rw [← mul_assoc,rate,mul_mul_mul_comm _ _ (damp ..),price_damp,price_damp,loss,loss,
    ← D.level_step hk,← E.level_step hk]
  exact h.scaled _ _ _ _ (width_lower ..) (level_le _ hk) (width_upper ..)
    (width_lower ..) (level_le _ hk) (width_upper ..) m w

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
