module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Distribute
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spectral localization from growth on both sides of the starting
sphere. No uniform gap at energy four is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Filter Real MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {μ : Measure ℝ} {ν : ℝ}

/-- All logarithmic radii are available. Here the transform parameter
is twice the displacement of the logarithmic radius. -/
def Growth (μ : Measure ℝ) (ν : ℝ) : Prop :=
  ∃ A : ℝ, ∀ t : ℝ, Integrable (fun D => exp (t * (4 - D))) μ ∧
    (∫ D, exp (t * (4 - D)) ∂μ) ≤ A * exp (ν * |t|)

private theorem upper [IsFiniteMeasure μ] {f : ℝ → ℝ} {A : ℝ}
    (h : ∀ t : ℝ, Integrable (fun D => exp (t * f D)) μ ∧
      mgf f μ t ≤ A * exp (ν * |t|)) : ∀ᵐ D ∂μ, f D ≤ ν := by
  have hb (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ D ∂μ, f D < ν + δ := by
    simp only [ae_iff, not_lt]
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    refine le_antisymm ?_ measureReal_nonneg
    have ht := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).mul_const A
    rw [zero_mul] at ht
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht'
    refine (measure_ge_le_exp_mul_mgf (ν + δ) ht' (h t).1).trans ?_
    refine (mul_le_mul_of_nonneg_left (h t).2 (exp_pos _).le).trans_eq ?_
    rw [abs_of_nonneg ht', mul_comm A, ← mul_assoc, ← exp_add]
    change exp _ * A = exp (-(δ * t)) * A
    congr 2
    ring
  obtain ⟨δ, _, hδ, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  filter_upwards [ae_all_iff.mpr (fun n => hb (δ n) (hδ n))] with D hD
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Tendsto (fun n => ν + δ n) atTop (𝓝 ν) by simpa using ht.const_add ν)
    (fun n => (hD n).le)

/-- A two-sided exponential bound on the radial norms localizes the
entire spectral measure, including components outside the magnetic space. -/
theorem Growth.support [IsFiniteMeasure μ] (h : Growth μ ν) :
    ∀ᵐ D ∂μ, |4 - D| ≤ ν := by
  obtain ⟨A, h⟩ := h
  let f (D : ℝ) := 4 - D
  have h₁ := upper (f := f) (μ := μ) (A := A) (ν := ν) h
  have h₂ : ∀ᵐ D ∂μ, (-f) D ≤ ν := by
    apply upper (A := A)
    intro t
    rw [mgf_neg]
    simpa only [mgf, Pi.neg_apply, f, mul_neg, neg_mul, abs_neg] using h (-t)
  filter_upwards [h₁, h₂] with D hu hl
  exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

/-- The squared norm read at logarithmic displacement `d + u` with the
template multiplied by `exp (4*u)`. The fixed distance `d` is nonnegative. -/
def propagated (μ : Measure ℝ) (d u : ℝ) : ℝ :=
  ∫ D, exp (u * (4 - D) - d * D) ^ 2 ∂μ

private theorem Growth.integrable (h : Growth μ ν) (d u : ℝ) :
    Integrable (fun D => exp (u * (4 - D) - d * D) ^ 2) μ := by
  obtain ⟨A, h⟩ := h
  refine ((h (2 * (u + d))).1.mul_const (exp (-8 * d))).congr (ae_of_all _ fun D => ?_)
  dsimp only
  rw [sq, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The lower bound is uniform in the allowed rate and still holds
if the displaced radius lies below the starting sphere. -/
theorem Growth.lower [IsFiniteMeasure μ] (h : Growth μ ν)
    (hν : 0 < ν) (hν' : ν ≤ 1) {d u : ℝ} (hd : 0 ≤ d)
    (hu : |u| ≤ 2 * (width ν : ℝ)) :
    μ.real univ * exp (-4 - 5 * d) ^ 2 ≤ propagated μ d u := by
  have h₁ := (width_bounds hν hν').2
  have ht : |u| * ν ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right hu hν.le, h₁]
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (integrable_const _) (h.integrable _ _)
  filter_upwards [h.support] with D hD
  have hm := (mul_le_mul_of_nonneg_left hD (abs_nonneg u)).trans ht
  rw [← abs_mul] at hm
  have hD' : D ≤ 5 := by linarith only [(abs_le.mp hD).1, hν']
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_le_exp]
  linarith only [(abs_le.mp hm).1, mul_le_mul_of_nonneg_left hD' hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
