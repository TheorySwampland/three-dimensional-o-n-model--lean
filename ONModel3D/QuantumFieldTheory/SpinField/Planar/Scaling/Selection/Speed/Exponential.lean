module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Tail

/-! The exponentially weighted supremum is continuous and comparable
on bounded windows, so integer sampling captures its square integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Filter MeasureTheory Set
open scoped Topology

variable {b : ℝ → ℝ} {t₀ ν B ℓ : ℝ}

/-- The same ratio estimate in opposite directions squeezes the
envelope to its value at the center. -/
theorem continuous_exponential (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) : Continuous (exponential b t₀ ν) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hc : Continuous fun t => Real.exp (ν * |t - s|) :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).rexp
  have ht := hc.tendsto s
  rw [sub_self, abs_zero, mul_zero, Real.exp_zero] at ht
  have hu := ht.mul_const (exponential b t₀ ν s)
  have hl := (tendsto_const_nhds (x := exponential b t₀ ν s)).div ht one_ne_zero
  rw [one_mul] at hu
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_
    (fun t => exponential_le_mul hν hb hB t s)
  intro t
  rw [Pi.div_apply, div_le_iff₀' (Real.exp_pos _), abs_sub_comm t s]
  exact exponential_le_mul hν hb hB s t

theorem exponential_compare (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) {s t : ℝ} (ht : t ∈ Icc s (s + ℓ)) :
    exponential b t₀ ν s ≤ Real.exp (ν * ℓ) * exponential b t₀ ν t ∧
    exponential b t₀ ν t ≤ Real.exp (ν * ℓ) * exponential b t₀ ν s := by
  have hd : |t - s| ≤ ℓ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_iff_le_add'.mpr ht.2
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hν)
  refine ⟨(exponential_le_mul hν hb hB s t).trans ?_, (exponential_le_mul hν hb hB t s).trans ?_⟩
  · rw [abs_sub_comm s t]
    exact mul_le_mul_of_nonneg_right hle (exponential_nonneg hν hb hB _)
  · exact mul_le_mul_of_nonneg_right hle (exponential_nonneg hν hb hB _)

/-- Integer square summability supplies the square integral and the
comparison needed on a logarithmic mesh of any fixed positive step. -/
theorem envelope_exponential (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) (hs : Summable fun n : ℕ => exponential b t₀ ν n ^ 2)
    (hℓ : 0 < ℓ) : Envelope (exponential b t₀ ν) ℓ := by
  refine ⟨exponential_nonneg hν hb hB, ?_, Real.exp (ν * ℓ),
    Real.one_le_exp_iff.mpr (mul_nonneg hν hℓ.le),
    Eventually.of_forall fun _ _ ht => exponential_compare hν hb hB ht⟩
  have hm := ((continuous_exponential hν hb hB).pow 2).measurable
  apply integrable_of_window (s₀ := 0) (t₀ := 0) zero_lt_one hm.aemeasurable
    (hs.mul_left (Real.exp (ν * 1) ^ 2))
  refine Eventually.of_forall fun n t ht => ?_
  have hle := (exponential_compare hν hb hB (s := time 0 1 n) (t := t) (ℓ := 1)
    ⟨ht.1.le, ht.2⟩).2
  simp only [time, one_mul, zero_add] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (exponential_nonneg hν hb hB _) hle _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
