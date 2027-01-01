module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Inclusion

/-! The activated and unactivated terms may be priced separately.
Each insertion changes the label set before the next test is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

open Label (State)
open Precision.Seed (Bare)
open Acceleration.Start (damp)

namespace Patch

variable (P : Patch I Z F u r X η θ C)
    (D : Finset I → Bare F u r X η θ B)

def Priced : Prop :=
  ∀ a b : Wide, η.val < a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ j S i z w, ∀ f g : Table.Map (Fiber F u r X),
      (∀ y, damp F (b.val-a.val) y.val * f y = g y) →
      N.eval _ (P.run b j S i z w) g =
        damp F (b.val-a.val) w.val * N.eval _ (P.run a j S i z w) f

def Compatible (D : Finset I → Bare F u r X η θ B) : Prop :=
  ∀ a b : Wide, η.val < a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ j S w, ∀ f g : Table.Map (Site × Fiber F u r X),
      (∀ y, damp F (b.val-a.val) y.2.val * f y = g y) →
      N.eval _ ((D S).run b j w) g =
        damp F (b.val-a.val) w.val * N.eval _ ((D S).run a j w) f

theorem natural (hp : P.Priced) (hd : Compatible D) : (P.total D).Natural := by
  intro a b ha hab hb j w f g he
  have hs (v : Label I Z) (y : Fiber F u r X) :
      damp F (b.val-a.val) y.val * slice v f y = slice v g y := by
    rw [slice,slice,N.pre_apply,N.pre_apply]
    exact he (v,y)
  rw [P.total_eval,P.total_eval,mul_add,mul_sum]
  refine congrArg₂ (· + ·) (hd a b ha hab hb j w.1.seen w.2 _ _ ?_) ?_
  · intro y
    rw [N.pre_apply,N.pre_apply]
    exact hs _ _
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => hp a b ha hab hb j _ i z w.2 _ _ (hs _)

end Patch

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
