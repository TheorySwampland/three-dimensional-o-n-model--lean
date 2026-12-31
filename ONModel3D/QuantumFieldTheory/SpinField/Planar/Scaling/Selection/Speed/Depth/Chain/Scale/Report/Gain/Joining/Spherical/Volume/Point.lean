module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Factor

/-! The potential at any Euclidean point is controlled by the surface potential times the Jacobian, with a single integrable radial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

def potential (p : ι → Space) (a : ι → ℝ) (R : ℝ) (z : Space) :=
  ENNReal.ofReal (((min R (reach p a z))^3)⁻¹)

theorem potential_measurable (p : ι → Space) (a : ι → ℝ) (R : ℝ) :
    Measurable (potential p a R) :=
  (((measurable_const.min reach_measurable).pow_const 3).inv).ennreal_ofReal

private theorem cube_price {b : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hb : 0 ≤ b) (h : d ≤ b*r) :
    ENNReal.ofReal ((r^3)⁻¹) ≤ ENNReal.ofReal (b^3) * ENNReal.ofReal ((d^3)⁻¹) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hb _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← div_eq_inv_mul,
    div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hd.le h 3

theorem pointwise [Nonempty ι] (z : Space) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, a i ≤ unit (x i) * t i) (hR : 0 < R) (D : ℝ) (y : Point 2) :
    above D (Network.Flow.reach x t (center y) / 2) ≤
      ENNReal.ofReal (8^3) * (jac y * potential (chart z ∘ x) a R (chart z y)) +
      ENNReal.ofReal (4^3) * tail (4*D+2) y := by
  let r := Network.Flow.reach x t (center y)
  have hr : 0 < r := Network.Flow.reach_pos
    (fun i => pos_of_mul_pos_right ((ha i).trans_le (ht i)) (unit_pos _).le) _
  rcases le_or_gt D (r/2) with h|h
  · rw [above_zero h]
    exact zero_le
  refine le_trans ((le_add_of_nonneg_left zero_le).trans_eq (above_eq (half_pos hr) h.le).symm) ?_
  rcases compare_reach z ha ht y with hc|hc
  · refine le_add_of_le_of_nonneg ?_ zero_le
    rw [← mul_assoc,jac,← ENNReal.ofReal_mul (by norm_num),← mul_pow]
    have hu := unit_pos y
    refine cube_price (half_pos hr) (lt_min hR (reach_pos ha _ _)) (by positivity) ?_
    exact (min_le_right _ _).trans (hc.trans_eq (by unfold r; ring))
  have hp : 0 < polar y := two_pos.trans_le (le_max_right _ _)
  refine le_add_of_nonneg_of_le zero_le ?_
  rw [tail,ite_eq_left (show polar y < 4*D+2 by change polar y ≤ 2*r at hc; linarith)]
  exact cube_price (half_pos hr) hp (by norm_num) (hc.trans_eq (by unfold r; ring))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
