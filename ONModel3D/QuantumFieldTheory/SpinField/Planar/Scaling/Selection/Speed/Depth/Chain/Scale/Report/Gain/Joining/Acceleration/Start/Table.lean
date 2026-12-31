module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transition

/-! A graph reading is normalized at its own weight. The formula for a differentiated row can therefore be tested at the output width before transporting it to the input width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


namespace Insertion

open Finset

variable {B : ℝ} (D : Insertion F u r X η θ B)

abbrev Reading (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  Wide → ℕ → Table.Map (Token F u r X)

structure Scaled (T : Reading F u r X) (η θ : Wide) : Prop where
  scale : ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ m w, price F a.val (chart w).val * T a m w = price F b.val (chart w).val * T b m w

variable {T : Reading F u r X}

theorem Scaled.pass (h : Scaled T η θ) (hn : k < n) (m : ℕ) (w : Token F u r X) :
    damp F ((θ.val-η.val)/n) (chart w).val *
      T (width D.room n (k+1)) m w = T (width D.room n k) m w := by
  have ht := width_step D.room hn
  have ha := width_lower D.room n (k+1)
  have hb := width_upper D.room n k
  have hm : (width D.room n (k+1)).val ≤ (width D.room n k).val :=
    ht.trans_le (sub_le_self _ (div_nonneg (sub_nonneg.mpr D.room.le) (Nat.cast_nonneg _)))
  apply mul_left_cancel₀ (price_pos F (width D.room n k).val (chart w).val).ne'
  rw [← mul_assoc,price_damp,← ht]
  exact h.scale _ _ ha hm hb m w

def evaluate (T : Reading F u r X) (n k m : ℕ) : N (Token F u r X) →ₗ[ℝ] ℝ where
  toFun μ := N.eval _ μ (T (width D.room (max n X.card) k) m)
  map_add' := fun μ ν => by rw [map_add]; rfl
  map_smul' := fun c μ => by rw [map_smul]; rfl

theorem evaluate_pass (h : Scaled T η θ) (hk : k < n) (m : ℕ)
    (μ : N (Token F u r X)) :
    D.evaluate T n (k+1) m ((D.operation n).relax k μ) = D.evaluate T n k m μ := by
  change N.eval _ (D.pass (max n X.card) μ) _ = N.eval _ μ _
  rw [pass,N.eval_push]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun w => ?_
  rw [N.pull_apply]
  exact Scaled.pass D h (hk.trans_le (le_max_left _ _)) m w

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
