module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Velocity
import Mathlib.Tactic.Linarith

/-! A repriced insertion acts on every compatible family of test
tables. A strict reserve of width suffices for boundedness after
each derivative, even on unbounded families of graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} (D : Record F W η θ B X)

def Natural :=
  ∀ a b : Wide, η.val < a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ (i : ℕ) (w : W) (f g : Table.Map W),
    (∀ y, damp F (b.val-a.val) (D.graph y) * f y = g y) →
      N.eval W (D.run b i w) g =
        damp F (b.val-a.val) (D.graph w) * N.eval W (D.run a i w) f

def Matches (T : Wide → Table.Map W) :=
  ∀ a b : Wide, η.val < a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ y, damp F (b.val-a.val) (D.graph y) * T a y = T b y

variable {T : Wide → Table.Map W} {a b : Wide}

theorem scale_iff (f g : Table.Map W) :
    (∀ w, damp F (b.val-a.val) (D.graph w) * f w = g w) ↔
      ∀ w, Slot.price F a.val (D.graph w) * f w = Slot.price F b.val (D.graph w) * g w := by
  refine forall_congr' fun w => ?_
  constructor
  · intro h
    rw [← h,← mul_assoc,price_damp,sub_sub_cancel]
  intro h
  apply mul_left_cancel₀ (Slot.price_pos F b.val (D.graph w)).ne'
  rw [← mul_assoc,price_damp,sub_sub_cancel,h]

theorem narrow_bound (hn : D.Natural) (ht : D.Matches T) (i : ℕ)
    (ha : η.val < a.val) (hb : a.val ≤ θ.val) :
    ∃ C : ℝ, ∀ w, ‖N.eval W (D.run a i w) (T a)‖ ≤ C := by
  let b : Wide := ⟨(η.val+a.val)/2,by
    constructor <;> linarith only [ha,η.nonneg,a.le_one]⟩
  have he : η.val < b.val := by
    change η.val < (η.val+a.val)/2
    linarith
  have ha' : b.val < a.val := by
    change (η.val+a.val)/2 < a.val
    linarith
  let n := X.card+1
  have h₁ : 0 < n := Nat.succ_pos _
  let d := (a.val-b.val)*n
  have h₂ : 0 < d := mul_pos (sub_pos.mpr ha') (Nat.cast_pos.mpr h₁)
  refine ⟨(n * Acceleration.Start.factor B d ^ (i+1)) * ‖T b‖,fun w => ?_⟩
  have hp : 0 ≤ damp F (a.val-b.val) (D.graph w) := (Real.exp_pos _).le
  rw [hn b a he ha'.le hb i w _ _ (ht b a he ha'.le hb),norm_mul,Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (N.norm_pair _ _) hp).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (D.cost b he.le (ha'.le.trans hb) i w) hp).trans ?_) (norm_nonneg _)
  have h := damp_loss D.one h₂ h₁ (Nat.le_succ X.card) F (D.graph w) i
  have hd : d/n = a.val-b.val := mul_div_cancel_right₀ _ (Nat.cast_pos.mpr h₁).ne'
  rw [hd] at h
  exact h

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
