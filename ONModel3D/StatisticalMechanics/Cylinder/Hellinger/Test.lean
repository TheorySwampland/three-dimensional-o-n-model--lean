module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Definition
import Mathlib.Tactic

/-! Products of square-integrable amplitudes and bounded continuous
observations. No finiteness of the reference measure is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {z : Z → Y} {s t : Z → ℝ}

theorem unit_mem (hs : Measurable s) (h : (∫ x, s x ^ 2 ∂ρ) = 1) : MemLp s 2 ρ :=
  (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr (integrable_of_integral_eq_one h)

theorem pair_int (hs : MemLp s 2 ρ) (ht : MemLp t 2 ρ) :
    Integrable (fun x => s x * t x) ρ := hs.integrable_mul ht

theorem test_int (f : Y →ᵇ ℝ) (hz : Measurable z) (hs : Integrable s ρ) :
    Integrable (fun x => f (z x) * s x) ρ :=
  hs.bdd_mul (f.continuous.measurable.comp hz).aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm (z x))

theorem test_mem (f : Y →ᵇ ℝ) (hz : Measurable z) (hs : MemLp s 2 ρ) :
    MemLp (fun x => f (z x) * s x) 2 ρ := by
  refine (hs.const_mul ‖f‖).mono
    ((f.continuous.measurable.comp hz).aestronglyMeasurable.mul hs.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

theorem Density.mem_a (h : Density ν a b K) : MemLp a 2 ν := unit_mem h.ca.measurable h.na

theorem Density.mem_b (h : Density ν a b K) : MemLp b 2 ν := unit_mem h.cb.measurable h.nb

omit [OpensMeasurableSpace Y] in
theorem Density.nonneg (h : Density ν a b K) : 0 ≤ K :=
  (integral_nonneg fun _ => div_nonneg (by positivity) (sq_nonneg _)).trans h.bound

omit [OpensMeasurableSpace Y] in
theorem Read.eventually (r : Read μ X u v ν a b q) :
    ∀ᶠ n in atTop, MemLp (u n) 2 (μ n) ∧ MemLp (v n) 2 (μ n) ∧
      (∫ x, u n x ^ 2 ∂μ n) = 1 := by
  filter_upwards [r.unit] with n h
  exact ⟨unit_mem h.1 h.2.2.1, unit_mem h.2.1 h.2.2.2, h.2.2.1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
