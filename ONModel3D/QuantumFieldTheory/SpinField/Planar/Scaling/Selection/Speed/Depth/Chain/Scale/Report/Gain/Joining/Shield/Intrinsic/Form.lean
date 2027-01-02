module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Terminal

/-! The unblocked inner density is the integral of the same proper diagrams, independently of the enumeration of the old items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open Network.Flow.Joint.Density (integrand integrand_form unblocked blocked_form)
open Room (tag Terminal)
variable {d : ℕ} {o : F.Tables}
    (S : F.Quantity o (Fin F.ends.count × Fin d)) (hS : S.weight = Weight.one)
    (K : F.Quantity o (Transfer.Pair F)) (hK : K.weight = Weight.one)
    (p : Fin d)

set_option maxHeartbeats 850000

def entries (W : Values) (q : Flow.Sphere) (n : ℕ) (w : Flow.Family) : ℝ :=
  (F.opened (F.insert S hS) K hK n).form W (w,q,p)

theorem form_same (hW : Symmetric F W) (R : Terminal F F.bound (w,q))
    (R' : Terminal F F.bound (z,q)) (he : nodes w = nodes z) :
    (F.insert S hS).form W (w,q,p) = (F.insert S hS).form W (z,q,p) := by
  change (∫ n : ℕ, (1/2:ℝ)^n * (integrand S hS).form W ((w,q,p),n) ∂Measure.count) =
    ∫ n : ℕ, (1/2:ℝ)^n * (integrand S hS).form W ((z,q,p),n) ∂Measure.count
  refine integral_congr_ae (.of_forall fun n => ?_)
  dsimp only
  have h := hW w z ⟨R.clear.legal,R.clear.tuned⟩ ⟨R'.clear.legal,R'.clear.tuned⟩ he
  rw [integrand_form S hS R W p n,integrand_form S hS R' W p n]
  dsimp only
  rw [h]
  refine congrArg₂ (· - ·) (sum_congr rfl fun i _ => ?_) rfl
  have hh : nodes (Flow.join w (F.limb i (tag (w,q),n))) =
      nodes (Flow.join z (F.limb i (tag (z,q),n))) := by
    rw [nodes_join,nodes_join,he]
    rfl
  rw [hW _ _ (R.joined i n) (R'.joined i n) hh]

variable (hf : Fit F) (hp : Slot.Placement F (1/3)) (ht : Ample F T F.bound)

include ht in
theorem entries_clear (hn : tag (w,q) ∉ F.blocked) :
    entries S hS K hK p W q n w = (F.insert S hS).form W (w,q,p) := by
  cases n with
  | zero => rfl
  | succ n => exact unblocked (E₀ := F.insert S hS) K hK W p n rfl ht.bounds.one hn

include hf hp ht in
theorem clear (hW : Symmetric F W) (R : Quota F q n w) (R' : Quota F q n z)
    (hw : tag (w,q) ∉ F.blocked) (hz : tag (z,q) ∉ F.blocked)
    (he : nodes w = nodes z) :
    entries S hS K hK p W q n w = entries S hS K hK p W q n z := by
  rw [entries_clear S hS K hK p ht hw,entries_clear S hS K hK p ht hz]
  exact form_same S hS p hW
    (ht.terminal hf hp ⟨R.proper.legal,R.proper.tuned,R.power,Room.fit_at hf R.buffer hw⟩)
    (ht.terminal hf hp ⟨R'.proper.legal,R'.proper.tuned,R'.power,Room.fit_at hf R'.buffer hz⟩) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
