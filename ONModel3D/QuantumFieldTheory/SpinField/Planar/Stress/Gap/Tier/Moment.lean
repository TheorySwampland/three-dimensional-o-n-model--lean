module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Probe

/-! # Even and odd Gaussian moment inequalities

Only the normal coordinate has to be integrated after the positive
tangential test has been evaluated. The condition on the degree is
exactly the radial integrability condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q r : ℝ} {g : Space → ℝ} {n : ℕ}

/-- Parity matching the order of the moment. -/
def Parity (n : ℕ) (g : Space → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Space), (-t) ^ n * g (-x) = t ^ n * g x

namespace Chart

variable (c : Chart a)

def tested (r : ℝ) (n : ℕ) (g : Space → ℝ) (t : ℝ) :=
  heat r t * t^n * probe r (c.row g t)

theorem tested_nonneg (h : Slice q a g) (hr : 0 < r) (hp : Parity n g) :
    0 ≤ᵐ[volume] c.tested r n g := by
  have he (t : ℝ) : c.tested r n g (-t) = c.tested r n g t := by
    unfold tested probe
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hk : (-t) ^ n * c.row g (-t) z = t ^ n * c.row g t z := by
      have hv := hp t (c.pt t (-z))
      rw [c.neg, neg_neg, ← c.turn_pt, h.even] at hv
      exact hv
    have ht : heat r (-t) = heat r t := by simp [heat]
    rw [ht]
    calc
      _ = heat r t * heat r z * ((-t) ^ n * c.row g (-t) z) := by ring
      _ = _ := by rw [hk]; ring
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ c.tested r n g t :=
    mul_nonneg (mul_nonneg (heat_pos _ _).le (pow_nonneg ht.le _)) (c.row_nonneg h hr ht)
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  exact ht.lt_or_gt.elim (fun h' => (hn _ (neg_pos.mpr h')).trans_eq (he t)) (hn t)

theorem moment_eq (h : Growth q g) (hr : 0 < r) (hn : 2*q < 3+n) :
    Integrable (c.tested r n g) ∧ moment r n a g = ∫ t, c.tested r n g t := by
  let f (x : Space) := heat r x * ⟪a,x⟫_ℝ^n * g x
  have hi : Integrable (f ∘ Function.uncurry c.pt) (volume.prod volume) :=
    (c.measure.integrable_comp_emb c.embedding).mpr (h.moment_integrable hr hn c.unit)
  have he : (fun t => ∫ z, (f ∘ Function.uncurry c.pt) (t,z)) = c.tested r n g := by
    funext t
    rw [tested, probe, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change heat r (c.pt t z) * ⟪a,c.pt t z⟫_ℝ ^ n * g (c.pt t z) = _
    have hh : heat r (c.pt t z) = heat r t * heat r z := by
      unfold heat
      rw [c.norm_sq, Real.norm_eq_abs, sq_abs, mul_add, Real.exp_add]
    rw [hh, c.inner_pt]
    unfold row
    ring
  constructor
  · rw [← he]
    exact hi.integral_prod_left
  · change (∫ x, f x) = _
    rw [← c.measure.integral_comp c.embedding, ← he, ← integral_prod _ hi]
    rfl

end Chart

theorem Slice.moment_nonneg (h : Slice q a g) (hr : 0 < r) (hn : 2*q < 3+n)
    (hp : Parity n g) : 0 ≤ moment r n a g := by
  obtain ⟨c⟩ := chart_exists h.unit
  rw [(c.moment_eq h.toGrowth hr hn).2]
  exact integral_nonneg_of_ae (c.tested_nonneg h hr hp)

theorem Slice.moment_pos (h : Slice q a g) (hg : 0 < g a) (hn : 2*q < 3+n)
    (hp : Parity n g) : ∀ᶠ R : ℝ in atTop, 0 < moment (R^2) n a g := by
  obtain ⟨c⟩ := chart_exists h.unit
  filter_upwards [c.row_pos h.toGrowth hg, eventually_gt_atTop (0 : ℝ)] with R hR hR'
  have hr : 0 < R^2 := by positivity
  obtain ⟨hi, he⟩ := c.moment_eq h.toGrowth hr hn
  rw [he, integral_pos_iff_support_of_nonneg_ae (c.tested_nonneg h hr hp) hi]
  apply volume.measure_pos_of_mem_nhds (x := (1 : ℝ))
  filter_upwards [(c.probe_cont h.toGrowth hr).eventually (lt_mem_nhds hR),
    lt_mem_nhds (zero_lt_one' ℝ)] with t ht ht'
  exact (mul_pos (mul_pos (heat_pos _ _) (pow_pos ht' _)) ht).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
