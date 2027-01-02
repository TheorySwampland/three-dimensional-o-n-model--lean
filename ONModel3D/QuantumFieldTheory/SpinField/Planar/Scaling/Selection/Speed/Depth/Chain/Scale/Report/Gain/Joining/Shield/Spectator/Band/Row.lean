module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkRow

/-! The unchanged bulk distribution and tracking rule only use same-width support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region budget)
open Network.Volume (Space)
open scoped Classical Topology NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {u r K b t : ℝ}
    {X Y : Finset Site} {η θ a : Wide}
    {w : Flow.Family} {y : Space} {B : Kernel} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

def row (h : Law F T u r b η θ B) (hb : Bulk.Size F u r b) (hE : MeasurableSet E)
    (a : Wide) (X : Finset Site) : Acceleration.Start.Local.Row F u r X (Bulk.costPerUnit F T b r * ‖B‖) where
  run w := Bulk.run h.normal hb T (Shell.adjust η a) hE w
  test f := by
    simp only [Bulk.eval]
    have ht := ((Bulk.measurable_weight F T b (Shell.adjust η a) hE).mul
      (Bulk.placed_measurable B T b (Shell.adjust η a) f)).comp
        (((show Measurable (fun v : Fiber F u r X => v.val) from measurable_subtypeVal).comp measurable_fst).prodMk
          measurable_snd)
    exact ht.stronglyMeasurable.integral_prod_right'.measurable
  nonneg := mul_nonneg (Bulk.costPerUnit_pos hb T).le (norm_nonneg B)
  bound := Bulk.run_bound h.normal hb _ _ _
  located w _ hy hw f hf := by
    rw [Bulk.eval]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (Acceleration.Start.Local.region_measurable r X)] with y hy'
    by_cases he : (w.val,y) ∈ Bulk.domain F T ∩ E
    · refine mul_eq_zero_of_right _ (h.vanish hw he.1 (Shell.adjust_le η a)
        (Shell.test f (site r y)) ?_)
      intro v hv
      have hv' := hv.enlarge le_rfl (Finset.insert_subset (show site r y ∈ X from hy') hy)
      exact (Shell.test_eq f (site r y) hv').trans (hf _ hy' hv)
    rw [Bulk.weight,indicator_of_notMem he,zero_mul]
    rfl

theorem row_eval (h : Law F T u r b η θ B) (hb : Bulk.Size F u r b) (hE : MeasurableSet E)
    (ha : η.val ≤ a.val) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((row h hb hE a X).run w) f =
      ∫ y in region r X, Bulk.weight F T b a E w.val y * Bulk.placed B F T b a f w.val y := by
  change N.eval _ (Bulk.run h.normal hb T (Shell.adjust η a) hE w) f = _
  rw [Shell.adjust,ite_eq_left ha]
  exact Bulk.eval _ _ _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
