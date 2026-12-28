module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Probe
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # The two-height quadratic form with one fixed tangential test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Chart

variable {a : Space} {q r : ℝ} {g : Space → ℝ} (c : Chart a)

theorem pair_nonneg (h : Slice q a g) (hr : 0 < r) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (v : ℝ) :
    0 ≤ probe r (c.row g (t+t)) + (2*v) * probe r (c.row g (t+s)) +
        v^2 * probe r (c.row g (s+s)) := by
  obtain ⟨B,_,hb⟩ := c.row_bound h.toGrowth (add_pos ht ht)
  obtain ⟨C,_,hc⟩ := c.row_bound h.toGrowth (add_pos ht hs)
  obtain ⟨D,_,hd⟩ := c.row_bound h.toGrowth (add_pos hs hs)
  have h₀ := c.row_cont h.toGrowth (add_pos ht ht).ne'
  have h₁ := c.row_cont h.toGrowth (add_pos ht hs).ne'
  have h₂ := c.row_cont h.toGrowth (add_pos hs hs).ne'
  have hpos := (c.row_pair h.positive ht hs v).probe_nonneg hr
    ((h₀.add (continuous_const.mul h₁)).add (continuous_const.mul h₂))
    (C := B + |2*v| * C + |v^2| * D) (by
      intro z
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hb _ (le_abs_self _) z) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hc _ (le_abs_self _) z) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd _ (le_abs_self _) z) (abs_nonneg _))
  have i₀ := c.row_integrable h.toGrowth hr (add_pos ht ht).ne'
  have i₁ := (c.row_integrable h.toGrowth hr (add_pos ht hs).ne').const_mul (2*v)
  have i₂ := (c.row_integrable h.toGrowth hr (add_pos hs hs).ne').const_mul (v^2)
  have i₃ : Integrable (fun z => heat r z * c.row g (t+t) z +
      2*v * (heat r z * c.row g (t+s) z)) := i₀.add i₁
  unfold probe at *
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₀ i₁, ← integral_add
    i₃ i₂]
  exact hpos.trans_eq (integral_congr_ae (.of_forall fun z => by ring))

theorem pair_sq (h : Slice q a g) (hr : 0 < r) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    probe r (c.row g (t+s)) ^ 2 ≤
      probe r (c.row g (t+t)) * probe r (c.row g (s+s)) := by
  have hd : discrim (probe r (c.row g (s+s))) (2 * probe r (c.row g (t+s)))
      (probe r (c.row g (t+t))) ≤ 0 :=
    discrim_le_zero fun v => (c.pair_nonneg h hr ht hs v).trans_eq (by ring)
  unfold discrim at hd
  linarith

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
