module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Restore

/-! A row that only adds marks sees tests on depths above the input
depth. For such a row the bounded inverse weight goes through the
insertion without requiring any positive exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Row

variable {C c : ℝ} (P : Row F u r X C)

def Increasing : Prop :=
  ∀ (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X)),
    (∀ y, depth w ≤ depth y.2 → f y = g y) →
    N.eval _ (P.run w) f = N.eval _ (P.run w) g

theorem Increasing.intertwine (h : P.Increasing) (hc : 1 ≤ c) (w : Fiber F u r X) :
    reduce hc 0 (P.run w) = (c⁻¹)^depth w • (P.discount hc).run w := by
  apply N.ext
  intro f
  rw [reduce_eval,map_smul,_root_.smul_apply,discount_eval,← map_smul]
  refine h w _ _ ?_
  intro y hy
  change testAt hc 0 f y = (c⁻¹)^depth w * testAt hc (depth w) f y
  rw [testAt_apply,testAt_apply,Nat.sub_zero,← mul_assoc,← pow_add,Nat.add_sub_of_le hy]

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
