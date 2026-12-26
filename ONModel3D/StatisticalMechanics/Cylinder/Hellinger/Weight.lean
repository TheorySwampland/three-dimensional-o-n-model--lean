module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Limit
import Mathlib.Tactic

/-! Weighted affinities and the errors from replacing both amplitudes by
their clipped ratios times the longer-time amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

variable {Z : Type} [MeasurableSpace Z]

def weight (ρ : Measure Z) (z : Z → Y) (s t : Z → ℝ) (f : Y →ᵇ ℝ) :=
  ∫ x, f (z x) * (s x * t x) ∂ρ

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
theorem weight_mul (ρ : Measure Z) (z : Z → Y) (s t : Z → ℝ) (f g : Y →ᵇ ℝ) :
    weight ρ z s t (f*g) = ∫ x, (f (z x) * s x) * (g (z x) * t x) ∂ρ := by
  unfold weight
  simp only [mul_apply, mul_mul_mul_comm (f _) (g _)]

theorem Density.model_error (h : Density ν a b K) (h' : Density ν a' b' K) (hM : 1 ≤ M) :
    |(∫ y, a y * a' y ∂ν) - weight ν id b b' (h.cut hM * h'.cut hM)| ≤
      3 * (√K / M) := by
  rw [weight_mul]
  refine (replace h.mem_a h'.mem_a (h.cut_mem hM) (h'.cut_mem hM) h'.na
    ((h.cut_square hM).trans (by norm_num))).trans ?_
  have hm : 0 < M := one_pos.trans_le hM
  refine (add_le_add (sqrt_le_sqrt (h.cut_error hM))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (h'.cut_error hM)) zero_le_two)).trans_eq ?_
  rw [sqrt_div h.nonneg, sqrt_sq hm.le]
  ring

theorem Read.physical_error (r : Read μ X u v ν a b q) (r' : Read μ X u' v' ν a' b' q)
    (h : Density ν a b K) (h' : Density ν a' b' K)
    (hX : ∀ᶠ n in atTop, Measurable (X n)) (hq : q ≤ 1) (hM : 1 ≤ M) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      |(∫ x, u n x * u' n x ∂μ n) -
        weight (μ n) (X n) (v n) (v' n) (h.cut hM * h'.cut hM)| ≤
      ε + 3 * (√K / M + 2 * √(1-q)) := by
  have he₁ := (sqrt_le_sqrt (h.discrepancy_le hM hq)).trans (allowance h.nonneg hM hq)
  have he₂ := (sqrt_le_sqrt (h'.discrepancy_le hM hq)).trans (allowance h.nonneg hM hq)
  have ht := (r.limit hX (h.cut hM)).sqrt.add ((r'.limit hX (h'.cut hM)).sqrt.const_mul 2)
  have hb := (r.test_square (h.cut hM)).eventually
    (gt_mem_nhds ((h.cut_square hM).trans_lt (by norm_num : (1:ℝ) < 4)))
  filter_upwards [hX, r.eventually, r'.eventually, hb, ht.eventually (gt_mem_nhds
    (show _ < ε + 3 * (√K / M + 2 * √(1-q)) from by linarith only [he₁, he₂, he]))]
    with n hx hu hu' hn hl
  rw [weight_mul]
  exact (replace hu.1 hu'.1 (test_mem _ hx hu.2.1) (test_mem _ hx hu'.2.1)
    hu'.2.2 hn.le).trans hl.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
