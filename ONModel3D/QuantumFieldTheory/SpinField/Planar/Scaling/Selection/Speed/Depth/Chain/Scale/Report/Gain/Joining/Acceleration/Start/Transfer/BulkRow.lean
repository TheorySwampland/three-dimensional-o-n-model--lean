module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Point

/-! Integration of a supported coefficient permits only the site of the insertion cell to be added. The estimate includes the measurable selection of a smaller integration region. -/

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

def row (h : Law F T u r b a₀ B) (hb : Size F u r b) (hE : MeasurableSet E)
    (a : Wide) (X : Finset Site) : Local.Row F u r X (costPerUnit F T b r * ‖B‖) where
  run w := run h.normal hb T (Shell.adjust a₀ a) hE w
  test f := by
    simp only [eval]
    have ht := ((measurable_weight F T b (Shell.adjust a₀ a) hE).mul
      (placed_measurable B T b (Shell.adjust a₀ a) f)).comp
        (((show Measurable (fun v : Fiber F u r X => v.val) from measurable_subtypeVal).comp measurable_fst).prodMk
          measurable_snd)
    exact ht.stronglyMeasurable.integral_prod_right'.measurable
  nonneg := mul_nonneg (costPerUnit_pos hb T).le (norm_nonneg B)
  bound := run_bound h.normal hb _ _ _
  located w _ hy hw f hf := by
    rw [eval]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (Local.region_measurable r X)] with y hy'
    by_cases he : (w.val,y) ∈ domain F T ∩ E
    · refine mul_eq_zero_of_right _ (h.vanish hw he.1 (Shell.adjust_le a₀ a)
        (Shell.test f (site r y)) ?_)
      intro v hv
      have hv' := hv.enlarge le_rfl (Finset.insert_subset (show site r y ∈ X from hy') hy)
      exact (Shell.test_eq f (site r y) hv').trans (hf _ hy' hv)
    rw [weight,indicator_of_notMem he,zero_mul]
    rfl

theorem row_eval (h : Law F T u r b a₀ B) (hb : Size F u r b) (hE : MeasurableSet E)
    (ha : a₀.val ≤ a.val) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((row h hb hE a X).run w) f =
      ∫ y in region r X, weight F T b a E w.val y * placed B F T b a f w.val y := by
  change N.eval _ (run h.normal hb T (Shell.adjust a₀ a) hE w) f = _
  rw [Shell.adjust,ite_eq_left ha]
  exact eval _ _ _ _ _ _ _

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
