module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Density

/-! The total variation integral over any measurable part of the cell region is linear in the size of its input and the number of occupied cells. -/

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

def costPerUnit (F : Frame κ) (T : Tuning κ) (b r : ℝ) :=
  Local.bill F b r * charge F T b

theorem costPerUnit_pos (hb : Size F u r b) (T : Tuning κ) : 0 < costPerUnit F T b r :=
  mul_pos (Local.bill_pos F hb.positive hb.spacing) (charge_pos ..)

theorem integrable (hb : Size F u r b) (T : Tuning κ) (a : Wide) (hE : MeasurableSet E)
    (w : Flow.Family) (X : Finset Site) :
    IntegrableOn (weight F T b a E w) (region r X) := by
  have h := (Local.inverse_integrable hb.positive hb.small w
    (Local.region_finite hb.spacing X)).mul_const (charge F T b)
  refine h.mono' ((measurable_weight F T b a hE).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact major hb T a E w z

theorem total (hb : Size F u r b) (T : Tuning κ) (a : Wide) (hE : MeasurableSet E)
    (w : Flow.Family) (X : Finset Site) :
    (∫ y in region r X, |weight F T b a E w y|) ≤
      Local.budget F X w * costPerUnit F T b r := by
  have he := Local.inverse_integrable hb.positive hb.small w (Local.region_finite hb.spacing X)
  refine (integral_mono (integrable hb T a hE w X).abs
    (he.mul_const (charge F T b)) (major hb T a E w)).trans ?_
  rw [integral_mul_const,costPerUnit,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Local.bulk_cost F hb.positive hb.small
    (mul_nonneg (by have := hb.spacing; positivity) Volume.unitVolume_pos.le)
    w (Local.region_finite hb.spacing X) (Local.region_volume hb.spacing X)) (charge_pos ..).le

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
