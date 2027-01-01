module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Register

/-! The Borel channel at a position carries the selected site and the restricted output word. Normality allows integration without norm continuity of moving atoms. -/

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

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

variable {B : Kernel} {a₀ : Wide} {E : Set (Flow.Family × Space)}

def placed (B : Kernel) (F : Frame κ) (T : Tuning κ) (b : ℝ) (a : Wide)
    (f : Table.Map (Site × Fiber F u r X)) (w : Flow.Family) (y : Space) :=
  B (Shell.test f (site r y)) (point F T b a w y)

set_option maxHeartbeats 900000 in
theorem placed_measurable (B : Kernel) (T : Tuning κ) (b : ℝ) (a : Wide)
    (f : Table.Map (Site × Fiber F u r X)) :
    Measurable (fun p : Flow.Family × Space => placed B F T b a f p.1 p.2) := by
  have h : Measurable (fun t : (Flow.Family × Space) × Site =>
      B (Shell.test f t.2) (point F T b a t.1.1 t.1.2)) :=
    measurable_from_prod_countable_left fun x =>
      (Table.measurable (B (Shell.test f x))).comp (measurable_point F T b a)
  simpa only [placed,Function.comp_def,id_eq] using! h.comp (measurable_id.prodMk ((Local.site_measurable r).comp measurable_snd))

set_option maxHeartbeats 900000 in
def channel (h : Normal B) (T : Tuning κ) (b : ℝ) (a : Wide) (w : Fiber F u r X) :
    Start.Channel Space (Site × Fiber F u r X) ‖B‖ where
  run y := N.reindex (Shell.target F u r X (site r y)) (Shell.measurable_target ..)
    (h.measure (point F T b a w.val y))
  test f := by
    change Measurable (placed B F T b a f w.val)
    simpa only [Function.comp_def] using!
      (placed_measurable B T b a f).comp (measurable_prodMk_left (x := w.val))
  nonneg := norm_nonneg _
  cost y := (N.reindex_bound _ _ _).trans (row_bound B (point F T b a w.val y))

def run (h : Normal B) (hb : Size F u r b) (T : Tuning κ) (a : Wide)
    (hE : MeasurableSet E) (w : Fiber F u r X) :=
  (channel h T b a w).push (N.density (integrable hb T a hE w.val X))

theorem eval (h : Normal B) (hb : Size F u r b) (T : Tuning κ) (a : Wide)
    (hE : MeasurableSet E) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (run h hb T a hE w) f =
      ∫ y in region r X, weight F T b a E w.val y * placed B F T b a f w.val y :=
  rfl

theorem run_bound (h : Normal B) (hb : Size F u r b) (T : Tuning κ) (a : Wide)
    (hE : MeasurableSet E) (w : Fiber F u r X) :
    ‖run h hb T a hE w‖ ≤ Local.budget F X w.val * (costPerUnit F T b r * ‖B‖) := by
  rw [← mul_assoc,mul_comm _ ‖B‖]
  exact (channel h T b a w).push.le_of_opNorm_le_of_le (channel h T b a w).bound
    ((N.norm_integralForm_le (integrable hb T a hE w.val X)).trans (total hb T a hE w.val X))

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
