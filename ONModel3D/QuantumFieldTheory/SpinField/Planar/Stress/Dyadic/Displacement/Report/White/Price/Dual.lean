module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Price
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dual moment bounds for successive reflected strips
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S U : Ω → Table I} {n : ℕ} {C D : ℝ}

def response (μ : Measure Ω) (S : Ω → Table I) (q : Table I → ℝ) :=
  ∫ σ, Gaussian.smooth q (S σ) ∂μ

def Dominates (μ : Measure Ω) (S : Ω → Table I) (n : ℕ) (C : ℝ) : Prop :=
  ∀ {M : ℝ} {q : Table I → ℝ}, Test q M →
    (response μ S q) ^ ((2:ℕ)^n) ≤ C * ∫ z, q z ^ ((2:ℕ)^n) ∂law I

theorem dominates_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Type) [Fintype I] :
    Dominates μ (fun _ => (0 : Table I)) 0 1 := by
  intro M q _
  simp only [response,Gaussian.smooth,add_zero,pow_zero,pow_one,integral_const,
    probReal_univ,one_smul,one_mul,le_refl]

omit [IsProbabilityMeasure μ] in
theorem Dominates.add (h : Dominates μ S n C) (hD : 0 ≤ D)
    (hs : ∀ {M : ℝ} {q : Table I → ℝ}, Test q M →
      (response μ U q)^2 ≤ D * response μ S (fun z => q z ^ 2)) :
    Dominates μ U (n+1) (D^((2:ℕ)^n) * C) := by
  intro M q hq
  simp only [pow_succ' (2:ℕ) n,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (hs hq) _).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h (Flow.square hq)) (by positivity)

def excess (n : ℕ) := ((((2:ℕ)^n):ℝ)-1)⁻¹

theorem depth (hn : 0 < n) : 2 ≤ (2:ℕ)^n :=
  (show 2=(2:ℕ)^1 by simp).trans_le (Nat.pow_le_pow_right (by decide) hn)

theorem excess_pos (hn : 0 < n) : 0 < excess n := by
  have hd : (2:ℝ) ≤ (((2:ℕ)^n):ℝ) := by exact_mod_cast depth hn
  exact inv_pos.mpr (by linarith)

theorem clip_power (hn : 0 < n) (ha : 0 ≤ a) :
    (a ^ excess n) ^ ((2:ℕ)^n) = a ^ (excess n + 1) := by
  have hd : (2:ℝ) ≤ (((2:ℕ)^n):ℝ) := by exact_mod_cast depth hn
  have he : excess n * (((2:ℕ)^n):ℝ) = excess n + 1 := by
    have hh : (((2:ℕ)^n):ℝ)-1 ≠ 0 := by linarith
    unfold excess
    field_simp
    ring
  rw [← Real.rpow_mul_natCast ha,Nat.cast_pow,he]

private theorem cancel (hn : 0 < n) (hC : 0 ≤ C)
    (h : a ^ ((2:ℕ)^n) ≤ C * a) : a ≤ C+1 := by
  rcases le_total a 1 with h₁|h₁
  · exact h₁.trans (le_add_of_nonneg_left hC)
  have hh := (pow_le_pow_right₀ h₁ (depth hn)).trans h
  have h₂ : a ≤ C := le_of_mul_le_mul_right (by simpa only [sq] using hh)
    (zero_lt_one.trans_le h₁)
  exact h₂.trans (le_add_of_nonneg_right zero_le_one)

theorem density_measurable (hS : Measurable S) :
    Measurable (Gaussian.density μ S) := by
  unfold Gaussian.density Gaussian.numerator
  have hm := (Gaussian.measurable_observation hS).stronglyMeasurable.integral_prod_left'
    (μ := μ)
  simpa only [one_mul] using hm.measurable

theorem Dominates.truncated (h : Dominates μ S n C) (hS : Measurable S)
    (hC : 0 ≤ C) (hn : 0 < n) (R : ℕ) :
    (∫ z, (min (Gaussian.density μ S z) (R:ℝ)) ^ (excess n+1) ∂law I) ≤ C+1 := by
  let p := Gaussian.density μ S
  have hp : Measurable p := density_measurable hS
  let q (z : Table I) := min (p z) (R:ℝ) ^ excess n
  have hz (z) : 0 ≤ min (p z) (R:ℝ) := le_min (Gaussian.density_nonneg μ S z)
    (Nat.cast_nonneg _)
  have hq (z) : 0 ≤ q z := Real.rpow_nonneg (hz z) _
  have ht : Test q ((R:ℝ)^excess n) := by
    refine ⟨(hp.min measurable_const).pow_const _, fun z => ?_⟩
    rw [abs_of_nonneg (hq z)]
    exact Real.rpow_le_rpow (hz z) (min_le_right _ _) (excess_pos hn).le
  have hu : (∫ z, (min (p z) (R:ℝ)) ^ (excess n+1) ∂law I) ≤ response μ S q := by
    rw [response, ← Gaussian.density_read hS ht]
    refine integral_mono_of_nonneg (.of_forall fun z => Real.rpow_nonneg (hz z) _)
      (Gaussian.numerator_mul_integrable hS Gaussian.unit ht) (.of_forall fun z => ?_)
    dsimp only
    rw [Real.rpow_add_one' (hz z) (by have := excess_pos hn; positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hq z)
  refine hu.trans (cancel hn hC ((h ht).trans (mul_le_mul_of_nonneg_left ?_ hC)))
  have he (z) : q z ^ ((2:ℕ)^n) = (min (p z) (R:ℝ)) ^ (excess n+1) :=
    clip_power hn (hz z)
  simp only [he]
  exact hu

theorem Dominates.moment (h : Dominates μ S n C) (hS : Measurable S)
    (hC : 0 ≤ C) (hn : 0 < n)
    (hi : Integrable (fun z => Gaussian.density μ S z ^ (excess n+1)) (law I)) :
    Gaussian.Moment μ S (excess n) (C+1) := by
  let p := Gaussian.density μ S
  let f (R : ℕ) (z : Table I) := min (p z) (R:ℝ) ^ (excess n+1)
  have hp : Measurable p := density_measurable hS
  have ht (z : Table I) : Tendsto (fun R => f R z) atTop (𝓝 (p z ^ (excess n+1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (p z))] with R hR
    exact (congrArg (fun u => u ^ (excess n+1)) (min_eq_left hR)).symm
  have hm (R : ℕ) : Measurable (f R) := (hp.min measurable_const).pow_const _
  have he (R : ℕ) (z : Table I) : ‖f R z‖ ≤ p z ^ (excess n+1) := by
    have hz : 0 ≤ min (p z) (R:ℝ) := le_min (Gaussian.density_nonneg μ S z)
      (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hz _)]
    exact Real.rpow_le_rpow hz (min_le_left _ _) (by have := excess_pos hn; positivity)
  have hh := tendsto_integral_of_dominated_convergence
    (F := f) (fun z => p z ^ (excess n+1))
    (fun R => (hm R).aestronglyMeasurable)
    hi (fun R => .of_forall (he R)) (.of_forall ht)
  exact ⟨hi,le_of_tendsto hh (.of_forall fun R => h.truncated hS hC hn R)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
