module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Signal
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The coarse reading has twice the standard deviation of the fine reading.
The same hidden table is used for both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open scoped NNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

private theorem map_normal_pair (σ : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun g => σ * g.1 + (Real.sqrt 3 * σ) * g.2) =
    (gaussianReal 0 1).map (fun g => (2 * σ) * g) := by
  have he := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
    (measurable_const_mul σ) (measurable_const_mul (Real.sqrt 3 * σ))
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero,
    mul_one, mul_one] at he
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    ((fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (σ * ·) (Real.sqrt 3 * σ * ·)) = _
  rw [← Measure.map_map measurable_add (by fun_prop), ← he,
    ← Measure.conv, gaussianReal_conv_gaussianReal, gaussianReal_map_const_mul, zero_add,
    mul_zero, mul_one]
  congr 1
  ext
  simp only [NNReal.coe_add, NNReal.coe_mk, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem map_noise_pair (ι : Type) [Fintype ι] (σ : ℝ) :
    ((noise ι).prod (noise ι)).map (fun u => σ • u.1 + (Real.sqrt 3 * σ) • u.2) =
      (noise ι).map (fun g => (2 * σ) • g) := by
  let ν := gaussianReal 0 1
  let f : ℝ × ℝ → ℝ := fun g => σ * g.1 + (Real.sqrt 3 * σ) * g.2
  have hp : MeasurePreserving f (ν.prod ν) (ν.map (2 * σ * ·)) :=
    ⟨by unfold f; fun_prop, map_normal_pair σ⟩
  have h := (measurePreserving_pi (fun _ : ι => ν.prod ν)
    (fun _ => ν.map (2 * σ * ·)) (fun _ => hp)).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ν) (fun _ => ν)).symm _)
  refine h.map_eq.trans ?_
  exact (Measure.pi_map_pi (μ := fun _ : ι => ν) (f := fun _ => (2 * σ * ·))
    (fun _ => (measurable_const_mul _).aemeasurable)).symm

/-- The two readings from an original table and two independent noise tables. -/
def signals (σ : ℝ) (u : (E × E) × E) : Signal ι :=
  (read id σ u.1, read id σ u.1 + (Real.sqrt 3 * σ) • u.2)

omit [Fintype ι] in
theorem measurable_signals (σ : ℝ) : Measurable (signals (ι := ι) σ) := by
  unfold signals Heat.read
  fun_prop

/-- Direct sampling law of the original table together with both readings. -/
def original (μ : Measure E) (σ : ℝ) : Measure (E × Signal ι) :=
  ((μ.prod (noise ι)).prod (noise ι)).map (fun u => (u.1.1, signals σ u))

theorem signal_eq_signals (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) :
    signal μ σ = ((μ.prod (noise ι)).prod (noise ι)).map (signals σ) := by
  have he := Measure.map_prod_map (μ.prod (noise ι)) (noise ι)
    (measurable_read measurable_id σ) measurable_id
  rw [Measure.map_id] at he
  rw [signal_eq_map μ hσ, observed, he, Measure.map_map
    (measurable_fst.prodMk (measurable_read measurable_id _))
    ((measurable_read measurable_id σ).prodMap measurable_id)]
  rfl

theorem map_original_signal (μ : Measure E) (σ : ℝ) :
    (original μ σ).map Prod.snd = ((μ.prod (noise ι)).prod (noise ι)).map (signals σ) := by
  have hm : Measurable (fun u => (u.1.1, signals (ι := ι) σ u)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_signals _)
  rw [original, Measure.map_map measurable_snd hm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
