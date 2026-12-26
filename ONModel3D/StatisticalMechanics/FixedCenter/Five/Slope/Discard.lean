module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Moment

/-! The cost of discarding the high-degree terms is linear in the omitted
variation. The same computation for the full ratio will control small radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1

variable {R R' F F' ρ p g a : ℝ → ℝ} {B H d : ℝ}

theorem Cut.keep (hc : Cut R R' F F' H) (hd : 0 < d) {x u v : ℝ} (hx : x ∈ U)
    (hu : d * u * R x = max 0 (F' x)) (hv : d * v * R x = R' x) :
    0 ≤ u ∧ u ≤ v := by
  have hp := hc.pos x hx
  constructor
  · exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left (hu.symm ▸ le_max_left _ _) hp) hd
  · apply le_of_mul_le_mul_left _ hd
    apply le_of_mul_le_mul_right _ hp
    rw [hu, hv]
    exact max_le (hc.slope _ hx) (hc.discard _ hx)

namespace Ratio

theorem integral_le (h : Ratio B p ρ R) (hc : Cut R R' F F' H) (hd : 0 < d)
    {A A' : ℝ → ℝ} (ha : Regular A A') (hn : ∀ x ∈ U, 0 ≤ A' x) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, d * g x * R x ≤ A' x) :
    (∫ x in U, g x * p x) ≤ B * (A 1 - A 0) / d := by
  rw [le_div_iff₀ hd, mul_comm _ d, ← integral_const_mul, ← ha.integral_unit, ← integral_const_mul]
  refine integral_unit_mono (continuousOn_const.mul (hg.mul (h.cont_p hc.full.cont)))
    (continuousOn_const.mul ha.slope) fun x hx => ?_
  rw [h.eq _ hx, ← mul_assoc, ← mul_assoc, mul_comm B]
  exact mul_le_mul (he _ hx) (h.upper _ hx) (h.base_pos hx).le (hn _ hx)

theorem discarded (h : Ratio B p ρ R) (hc : Cut R R' F F' H) (hd : 0 < d)
    (ha : ContinuousOn a U) (hg : ContinuousOn g U)
    (he : ∀ x ∈ U, d * g x * R x = max 0 (F' x)) (hv : ∀ x ∈ U, d * a x * R x = R' x) :
    (∫ x in U, (a x - g x) * p x) ≤ B * H / d := by
  refine (h.integral_le hc hd (hc.full.sub hc.low) (fun x hx => sub_nonneg.mpr (hc.discard x hx))
    (ha.sub hg) (fun x hx => ?_)).trans ?_
  · simp only [Pi.sub_apply, mul_sub, sub_mul, he _ hx, hv _ hx]
    exact sub_le_sub_left (le_max_right _ _) _
  · rw [hc.initial, sub_self, sub_zero]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc.tail h.pos.le) hd.le

theorem full_cost (h : Ratio B p ρ R) (hc : Cut R R' F F' H) (hd : 0 < d)
    (ha : ContinuousOn a U) (hv : ∀ x ∈ U, d * a x * R x = R' x) :
    (∫ x in U, a x * p x) ≤ B * (R 1 - R 0) / d :=
  h.integral_le hc hd hc.full hc.slope ha (fun x hx => (hv x hx).le)

end Ratio

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
