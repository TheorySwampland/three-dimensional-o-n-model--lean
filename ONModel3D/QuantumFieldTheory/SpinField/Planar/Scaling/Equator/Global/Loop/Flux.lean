module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Passage from the velocity-weighted cell integrals to the actual
short-tube reading. The choice of the finite set of pressure bands is
made at fixed mesh and precedes the limit in the cell parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

namespace Pressure

/-- The main arc and the dyadic bands are paid at strong source
scale. The cost of the last piece adjacent to each junction is kept
separate until the angular mesh is sent to zero. -/
def bulk (C m : ℝ) := C * m ^ (-1 / 4 + 1 / 2000 : ℝ) + cost C m

/-- Cell estimates for one moving tube. The pressure bound on the
velocity integral is uniform in the position of the moving end. -/
structure Sweep (m B C q D h a : ℝ) where
  bands : Finset ℕ
  flow : ℝ → ℝ → ℝ
  middle : ℝ → ℝ
  tip : ℝ → ℝ
  shell : ℕ → ℝ → ℝ
  budget : ℕ → ℝ
  read : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ), a ≤ (∫ t in Ioc 0 h, flow η t) + ε
  split : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn (flow η) (Ioc 0 h) ∧ ∀ t ∈ Ioc 0 h,
    flow η t ≤ middle η + (∑ j ∈ bands, shell j η) + tip η
  fixed : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    middle η ≤ C * m ^ (-1 / 4 + 1 / 2000 : ℝ) + ε
  short : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    tip η ≤ D * (h ^ (1 / 8 : ℝ) * log (exp 1 / h)) + ε
  upper : ∀ j ∈ bands, ∀ ε : ℝ, 0 < ε → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    shell j η ≤ budget j + ε
  estimates : ∀ j ∈ bands, Arc m B C (band q j) (budget j)

theorem tendsto_bulk (C : ℝ) : Tendsto (bulk C) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 499 / 2000 by norm_num)).const_mul C
  unfold bulk
  rw [show (-1 / 4 + 1 / 2000 : ℝ) = -(499 / 2000) by norm_num]
  simpa only [mul_zero, zero_add] using h.add (tendsto_cost C)

variable {m B C q D h a : ℝ}

private theorem integrated {f : ℝ → ℝ} {c : ℝ} (hh : 0 ≤ h)
    (hf : IntegrableOn f (Ioc 0 h)) (hu : ∀ t ∈ Ioc 0 h, f t ≤ c) :
    (∫ t in Ioc 0 h, f t) ≤ h * c := by
  refine (setIntegral_mono_on hf (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc hu).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hh, smul_eq_mul]

/-- Apply the local pressure comparison separately to each of the
finitely many bands before passing to the small-cell limit. -/
theorem Sweep.bound (s : Sweep m B C q D h a) (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hB : B * m ^ (-1 / 4 : ℝ) ≤ m ^ (-1 / 16 : ℝ))
    (hq : 0 < q) (hq' : q ≤ 1) (hh : 0 ≤ h) :
    a ≤ h * (bulk C m + D * (h ^ (1 / 8 : ℝ) * log (exp 1 / h))) := by
  let U := C * m ^ (-1 / 4 + 1 / 2000 : ℝ)
  let W := D * (h ^ (1 / 8 : ℝ) * log (exp 1 / h))
  have hb := finite s.bands s.estimates hm hC hB hq hq'
  have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht := ((((he.const_add U).add ((he.const_mul (s.bands.card : ℝ)).const_add
    (cost C m))).add (he.const_add W)).const_mul h).add he
  simp only [add_zero, mul_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hu : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j ∈ s.bands, s.shell j η ≤ s.budget j + ε :=
    (eventually_all_finset s.bands).mpr fun j hj => s.upper j hj ε hε
  obtain ⟨η, ha, ⟨hi, hflow⟩, hu', hv, hw⟩ :=
    ((s.read ε hε).and (s.split.and (hu.and ((s.fixed ε hε).and (s.short ε hε))))).exists
  have hs : (∑ j ∈ s.bands, s.shell j η) ≤ cost C m + s.bands.card * ε := by
    refine (Finset.sum_le_sum hu').trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add hb le_rfl
  exact ha.trans (add_le_add ((integrated hh hi hflow).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hv hs) hw) hh)) le_rfl)

variable {M D₀ : ℝ → ℝ} {J : ℝ → ℝ × ℝ → ℝ} {d : ℝ → ℕ → ℕ → ℝ × ℝ → ℝ}

/-- The strong-source scale may depend on the field. The coefficient
of the short-end estimate is entirely unrestricted in that scale. -/
theorem tube (hM : Tendsto M atTop atTop) (hC : 0 ≤ C) (hq : 0 < q) (hq' : q ≤ 1)
    (hi : ∀ᶠ T in atTop, Integrable (J T))
    (hj : Tendsto (fun T => ∫ z, |J T z|) atTop (𝓝 0))
    (hs : ∀ᶠ T in atTop, ∀ᶠ n in atTop, ∀ l ∈ Finset.Ioc (4 * n) (12 * n),
      Integrable (d T n l) ∧ Nonempty (Sweep (M T) B C q (D₀ T) (arc n) (∫ z, |d T n l z|))) :
    Tube J d (bulk C ∘ M) D₀ := by
  refine ⟨hi, hj, (tendsto_bulk C).comp hM, ?_⟩
  filter_upwards [hM.eventually_ge_atTop 1, hM.eventually (threshold B), hs] with T hm hB ht
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn'
  intro l hl
  obtain ⟨hd, ⟨s⟩⟩ := hn l hl
  exact ⟨hd, s.bound hm hC hB hq hq' (div_nonneg pi_pos.le (by positivity))⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
