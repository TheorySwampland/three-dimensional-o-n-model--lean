module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Volume

/-! The uncut part of an inward bulk insertion is a cubic density multiplied by the ratio of the two graph prices. -/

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

open Slot (price price_pos)

def charge (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) :=
  (T*F.period)^3 * constant F i b (T*F.period)

theorem charge_pos (F : Frame κ) (i : Fin F.ends.count) (hT : 1 ≤ T) (b : ℝ) :
    0 < charge F i T b :=
  mul_pos (pow_pos (mul_pos (one_pos.trans_le hT) F.period_pos) _) (constant_pos ..)

def density (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (η : Wide) (n : ℕ)
    (w : Flow.Family) (z : Space) : ℝ :=
  ((tone F T b w z).val^3)⁻¹ * ((F.ratio.val^3)^(n+1) *
    price F η.val (added F i T b n w z) / price F η.val w)

theorem density_measurable (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (η : Wide) (n : ℕ) :
    Measurable fun p : Flow.Family × Space => density F i T b η n p.1 p.2 :=
  (((measurable_subtypeVal.comp (tone_measurable F T b)).pow_const 3).inv).mul
    ((measurable_const.mul ((Slot.measurable_price F η.val).comp
      (added_measurable F i T b n))).div ((Slot.measurable_price F η.val).comp measurable_fst))

theorem cubic (F : Frame κ) (hT : 1 ≤ T) (hb : 0 < b) (w : Flow.Family) (z : Space) :
    ((tone F T b w z).val^3)⁻¹ ≤ inverse b w z * (T*F.period)^3 := by
  have hc := cap_pos hb w z
  have ha : 0 < (tone F T b w z).val := (tone F T b w z).property
  rw [inverse,← div_eq_inv_mul,le_div_iff₀ (by positivity),← div_eq_inv_mul,
    div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hc.le (tone_large F hT hb w z) _

theorem density_bound (h : Fit F) (i : Fin F.ends.count) (hT : 1 ≤ T)
    (hb : 0 < b) (hb' : b ≤ 2) (η : Wide) (n : ℕ) (w : Flow.Family) (z : Space) :
    |density F i T b η n w z| ≤ inverse b w z * (charge F i T b * (1/4)^n) := by
  have hL := one_le_mul_of_one_le_of_one_le hT F.period_gt.le
  have hh := branch_price (w := w) (y := WithLp.ofLp z) h i hb' hL
    (tone_le F hT hb w z) (tone_large F hT hb w z) n η
  have hp : 0 < (tone F T b w z).val := (tone F T b w z).property
  have hr : 0 < F.ratio.val := F.ratio.property
  have hd := price_pos F η.val (added F i T b n w z)
  have hw := price_pos F η.val w
  rw [density,abs_of_nonneg (by positivity),charge,← mul_assoc (inverse b w z),
    ← mul_assoc]
  rw [mul_assoc (inverse b w z * _)]
  exact mul_le_mul (cubic F hT hb w z) ((div_le_iff₀ hw).mpr hh) (by positivity)
    (mul_nonneg (inverse_nonneg hb w z) (pow_nonneg (zero_le_one.trans hL) _))

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
