module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Drift

/-! The translated drift term is independent of the width after restoring prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Drift

open scoped NNReal

variable {f : ℝ → ℝ} {s : ℝ≥0} {t : ℝ} {a₀ θ : Wide}

theorem paired (e : VectorSeries.Series f K s t) (hw : a₀.val < θ.val) (hK : 1 ≤ K)
    (z : ℝ) (hz : ‖z‖ < (s:ℝ)) (a : Wide) (w : Fiber F u r X)
    (P : Table.Map (Site × Fiber F u r X)) (V : Site → Values)
    (hP : ∀ z, Slot.price F a.val z.2.val * P z = amount c z.2.val * V z.1 z.2.val) :
    HasSum (fun j => z^j * (Slot.price F a.val w.val *
      N.eval _ ((bare F u r X e hw hK).run a j w) P))
      (amount c w.val * (f (t+z) * read w V)) := by
  have hs := (translate e hw hK z hz a w P).mul_left (Slot.price F a.val w.val)
  rw [mul_left_comm _ (f (t+z)),read_test w P V hP,mul_left_comm (f (t+z))] at hs
  exact hs.congr_fun fun _ => mul_left_comm ..

theorem balance (e : VectorSeries.Series f K s t) (hw : a₀.val < θ.val) (hK : 1 ≤ K)
    {a b : Wide} (j : ℕ) (w : Fiber F u r X) (P Q : Table.Map (Site × Fiber F u r X))
    (h : ∀ y, Slot.price F a.val y.2.val * P y = Slot.price F b.val y.2.val * Q y) :
    Slot.price F a.val w.val * N.eval _ ((bare F u r X e hw hK).run a j w) P =
      Slot.price F b.val w.val * N.eval _ ((bare F u r X e hw hK).run b j w) Q := by
  change _ * N.eval _ ((point F u r X (e.bound j)).row.run w) _ =
    _ * N.eval _ ((point F u r X (e.bound j)).row.run w) _
  rw [point_eval,point_eval,mul_left_comm (Slot.price F a.val _),
    mul_left_comm (Slot.price F b.val _),sum,sum]
  apply congrArg (e.z j * ·)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · exact h (Shell.mark m w,w)
  rw [mul_zero,mul_zero]

end Drift

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
