module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Length

/-! Exact expansion against any exterior test, retaining the registered cell. The graph price cancels on a normalized test. -/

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

theorem step_eval (n m : ℕ) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.layer b j η z hz X r n).step m w) f =
      if IsPoint w.val m then
        factor η T b n m (scalar b j z n) w * f (result T b n m w) else 0 := by
  rw [PointRow.step]
  split
  · change N.eval _ (_ • N.dirac _) _ = _
    rw [map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  rw [map_zero,_root_.zero_apply]

theorem correction_eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.correction b j η z hz X r).run w) f =
      ∑' n : ℕ, ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        factor η T b n m (scalar b j z n) w * f (result T b n m w) else 0 := by
  have hh := Local.Row.eval_sum (fun n => (p.layer b j η z hz X r n).row)
    (sum_fee F T K) w f
  refine hh.trans ?_
  exact tsum_congr fun n => ((p.layer b j η z hz X r n).eval_all w f).trans
    (Finset.sum_congr rfl fun m _ => p.step_eval b j η z hz n m w f)

theorem physical_eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X))
    (V : Site → Flow.Family → ℝ)
    (hf : ∀ t, Slot.price F η.val t.2.val * f t = V t.1 t.2.val) :
    Slot.price F η.val w.val * N.eval _ ((p.correction b j η z hz X r).run w) f =
      ∑' n : ℕ, ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        scalar b j z n (entry m w.val) * V (cell F u r X (leg w.val m))
          (output F T b n (entry m w.val)) else 0 := by
  rw [correction_eval,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    rw [factor,← mul_assoc,mul_div_cancel₀ _ (Slot.price_pos F η.val w.val).ne',mul_assoc,hf,
      (p.support b n w hm w.property).2.1]
    rfl
  exact mul_zero _

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
