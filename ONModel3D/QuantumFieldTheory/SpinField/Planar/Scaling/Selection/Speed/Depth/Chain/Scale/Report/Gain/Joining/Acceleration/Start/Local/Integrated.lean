module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Image

/-! Integrating the weighted positional kernel against the cell partition preserves the support rule used by the unlabelled and labelled recursions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}

def bill (F : Frame κ) (b r : ℝ) := bulkCost F b ((2*r)^3 * unitVolume)

theorem bill_pos (F : Frame κ) (hb : 0 < b) (hr : 0 < r) : 0 < bill F b r :=
  bulkCost_pos F hb (mul_nonneg (by positivity) unitVolume_pos.le)

namespace Image

variable {C : ℝ} (P : Image F u r X b C)

theorem bound (w : Fiber F u r X) :
    ‖P.run w‖ ≤ (X.card + Slot.size F w.val) * (bill F b r*C) := by
  have h := inverse_integrable P.lower P.small w.val (region_finite P.pos X)
  refine (N.weighted_bound _ _ _).trans ((integral_mono (P.integrable_weight w).abs
    (h.mul_const C) (P.major w)).trans ?_)
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (bulk_cost F P.lower P.small (mul_nonneg (by have := P.pos; positivity) unitVolume_pos.le)
      w.val (region_finite P.pos X) (region_volume P.pos X)) P.nonneg

theorem located (w : Fiber F u r X) (hy : Y ⊆ X) (hw : Carrier F u r Y w.val)
    (f : Table.Map (Site × Fiber F u r X))
    (hf : ∀ x, x.1 ∈ X → Carrier F u r (insert x.1 Y) x.2.val → f x = 0) :
    N.eval _ (P.run w) f = 0 := by
  rw [P.eval]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (region_measurable r X)] with z hz
  by_cases ht : P.weight w z = 0
  · exact mul_eq_zero_of_left ht _
  exact mul_eq_zero_of_right _ (hf (P.result w z) hz (P.support w z hz ht Y hy hw))

end Image

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
