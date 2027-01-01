module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Monotone

/-! The count change on every active contact is the chain length. Passing to stronger marked prices therefore contracts each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {d : ℕ}

namespace Setup

variable (p : Setup F T u) (b : End F) (j : Fin d) (η : Wide)
    (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K)

include p in
theorem depth (n : ℕ) (w : Fiber F u r X) (hm : IsPoint w.val m) :
    Local.Row.depth (result T b n m w).2 = Local.Row.depth w + n := by
  let a : Fin w.val.1 := ⟨m,hm.1⟩
  have he : leg w.val m = w.val.2 a := slot_eq w.val a 0
  have ha : (w.val.2 a).marks = 0 := he ▸ (show (leg w.val m).marks = 0 from hm.2)
  obtain ⟨_,hh⟩ := p.ample
  rw [Local.Row.depth,Local.Row.depth,(p.support b n w hm w.property).2.1,entry,he]
  exact output_count hh.margins p.fit w.property.1 ha b n

theorem increasing :
    (p.correction b j η z hz X r).Increasing := by
  intro w f g h
  rw [correction_eval,correction_eval]
  refine tsum_congr fun n => Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    rw [h _ ((Nat.le_add_right ..).trans_eq (p.depth b n w hi).symm)]
  rfl

theorem charged {c : ℝ} (hc : 1 ≤ c)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X))
    (V : Site → Flow.Family → ℝ)
    (hf : ∀ t, Slot.price F η.val t.2.val * f t = V t.1 t.2.val) :
    Slot.price F η.val w.val * N.eval _ (((p.correction b j η z hz X r).discount hc).run w) f =
      ∑' n : ℕ, ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        (c⁻¹)^n * scalar b j z n (entry m w.val) * V (cell F u r X (leg w.val m))
          (output F T b n (entry m w.val)) else 0 := by
  rw [Local.Row.discount_eval]
  let W := fun a : Site => fun x : Flow.Family =>
    (c⁻¹)^(count x.2 - Local.Row.depth w) * V a x
  have he (t : Site × Fiber F u r X) :
      Slot.price F η.val t.2.val * Local.Row.testAt hc (Local.Row.depth w) f t =
        W t.1 t.2.val := by
    rw [Local.Row.testAt_apply,mul_left_comm,hf]
    rfl
  rw [physical_eval _ _ _ _ _ _ w _ W he]
  refine tsum_congr fun n => Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    have hs := p.depth b n w hi
    rw [Local.Row.depth,(p.support b n w hi w.property).2.1] at hs
    unfold W
    rw [hs,Nat.add_sub_cancel_left,mul_left_comm,mul_assoc]
  rfl

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
