module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Bulk

/-! The unbounded positional density has linear total variation in the registered volume and the current graph size, with constants independent of the number of sites. -/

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

def inverse (b : ℝ) (w : Flow.Family) (y : Space) := ((cap b w y)^3)⁻¹

theorem inverse_nonneg (hb : 0 < b) (w : Flow.Family) (y : Space) :
    0 ≤ inverse b w y := (inv_pos.mpr (pow_pos (cap_pos hb w y) _)).le

theorem inverse_measurable (b : ℝ) :
    Measurable fun p : Flow.Family × Space => inverse b p.1 p.2 := ((cap_measurable b).pow_const 3).inv

theorem inverse_integrable (hb : 0 < b) (hb' : b ≤ 2) (w : Flow.Family)
    (hE : volume E ≠ ⊤) : IntegrableOn (inverse b w) E := by
  have hm : Measurable (inverse b w) :=
    (inverse_measurable b).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (inverse_nonneg hb w))]
  exact (cap_integral hb hb' w hE).trans_lt ENNReal.ofReal_lt_top

def bulkCost (F : Frame κ) (b H : ℝ) :=
  (b^3)⁻¹ * H + 3 / gapRate F.ratio.val + unitVolume

theorem bulkCost_pos (F : Frame κ) (hb : 0 < b) {H : ℝ} (hH : 0 ≤ H) :
    0 < bulkCost F b H := by
  have := gapRate_pos F.ratio.val
  have := unitVolume_pos
  unfold bulkCost
  positivity

theorem bulk_cost {X : Finset Site} (F : Frame κ) (hb : 0 < b) (hb' : b ≤ 2) {H : ℝ} (hH : 0 ≤ H)
    (w : Flow.Family) (hE : volume E ≠ ⊤) (h : volume.real E ≤ X.card * H) :
    ∫ y in E, inverse b w y ≤ (X.card + Slot.size F w) * bulkCost F b H := by
  have hg : 0 ≤ gaps w.2 2 := Volume.nonneg _ _ _
  have hv := unitVolume_pos
  have hh := gapRate_pos F.ratio.val
  have hcost : ∫ y in E, inverse b w y ≤
      (b^3)⁻¹ * volume.real E + (3*gaps w.2 2 + w.1*unitVolume) := by
    have hvol : 0 ≤ volume.real E := measureReal_nonneg
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (inverse_integrable hb hb' w hE)
      (.of_forall (inverse_nonneg hb w))]
    exact cap_integral hb hb' w hE
  refine hcost.trans ?_
  have hc : X.card + Slot.size F w ≥ (X.card:ℝ) :=
    le_add_of_nonneg_right (cost_nonneg F w)
  have hw : X.card + Slot.size F w ≥ (w.1:ℝ) := by
    rw [Slot.size]; linarith only [mul_nonneg hh.le hg,Nat.cast_nonneg X.card (α := ℝ),
      Nat.cast_nonneg (count w.2) (α := ℝ)]
  have he : X.card + Slot.size F w ≥ gapRate F.ratio.val * gaps w.2 2 := by
    rw [Slot.size]; exact le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_left (by positivity))
  rw [bulkCost,mul_add,mul_add,← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right hw hv.le)
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b^3)⁻¹)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
    exact le_of_eq (by field_simp)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
