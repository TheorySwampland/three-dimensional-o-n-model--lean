module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalMoment
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Two ordinary slots in a common small cell contribute five powers
of its radius. A single slot contributes at least two powers for radii
at most one. Both estimates leave the other slots in a single L² norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

theorem abs_integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {f g : X → ℝ} (hf : Integrable (fun x => (f x)^2) ρ)
    (hg : Integrable (fun x => (g x)^2) ρ) :
    |∫ x, f x * g x ∂ρ| ≤ Real.sqrt (∫ x, (f x)^2 ∂ρ) * Real.sqrt (∫ x, (g x)^2 ∂ρ) := by
  have hmem {u : X → ℝ} (hu : Integrable (fun x => (u x)^2) ρ) :
      MemLp (fun x => |u x|) (ENNReal.ofReal 2) ρ := by
    have hm : AEStronglyMeasurable (fun x => |u x|) ρ := by
      simpa only [Real.sqrt_sq_eq_abs] using hu.aemeasurable.sqrt.aestronglyMeasurable
    norm_num
    exact (memLp_two_iff_integrable_sq hm).mpr (by simpa only [sq_abs] using hu)
  have htwo : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg htwo
    (ae_of_all _ (fun _ => abs_nonneg _)) (ae_of_all _ (fun _ => abs_nonneg _)) (hmem hf) (hmem hg)
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [abs_mul,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using h

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

theorem local_pair_bound_of_moment (hi : ∀ (n : ℕ) (f : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure) (hm : HasLocalMoment μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field N → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M L : ℝ), 0 < r → 0 ≤ M → 0 ≤ L → ∀ f g : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) → (∀ y, r < ‖y-x‖ → f y = 0) →
      (∀ y, r < ‖y-x‖ → g y = 0) →
      |∫ ω, ω f * ω g * H ω ∂μ.toMeasure| ≤
        D * r^5 * M * L * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) := by
  obtain ⟨C,hC,hbound⟩ := hm 2
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro H hH x r M L hr hM hL f g hf hg hsf hsg
  have hs₂ (u : SpinTest N) : Integrable (fun ω : Field N => ((ω u)^2)^2) μ.toMeasure := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul] using
      hi (2*2) (fun _ => u)
  have hb (u : SpinTest N) {A : ℝ} (hA : 0 ≤ A) (hu : ∀ y, ‖u y‖ ≤ A)
      (hs : ∀ y, r < ‖y-x‖ → u y = 0) :
      Real.sqrt (∫ ω, ((ω u)^2)^2 ∂μ.toMeasure) ≤ Real.sqrt C * (r^5 * A^2) := by
    have hu' := hbound x r A hr hA u hu hs
    simp only [pow_mul] at hu'
    exact (Real.sqrt_le_sqrt hu').trans_eq
      (by rw [Real.sqrt_mul hC.le,Real.sqrt_sq (by positivity)])
  have hfg : Integrable (fun ω : Field N => (ω f * ω g)^2) μ.toMeasure := by
    simpa [Fin.prod_univ_succ,sq,mul_assoc] using hi 4 ![f,g,f,g]
  have hp : (∫ ω, (ω f * ω g)^2 ∂μ.toMeasure) ≤ C * (r^5 * M * L)^2 := by
    simp only [mul_pow]
    refine (le_abs_self _).trans ((abs_integral_mul_le_sqrt (hs₂ f) (hs₂ g)).trans ?_)
    refine (mul_le_mul (hb f hM hf hsf) (hb g hL hg hsg) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hC.le]
    ring
  refine (abs_integral_mul_le_sqrt hfg hH).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  refine (Real.sqrt_le_sqrt hp).trans_eq ?_
  rw [Real.sqrt_mul hC.le,Real.sqrt_sq (by positivity)]
  ring


theorem exists_local_pair_bound (he : InfraredControl β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field N → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M L : ℝ), 0 < r → 0 ≤ M → 0 ≤ L → ∀ f g : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) → (∀ y, r < ‖y-x‖ → f y = 0) →
      (∀ y, r < ‖y-x‖ → g y = 0) →
      |∫ ω, ω f * ω g * H ω ∂μ.toMeasure| ≤
        D * r^5 * M * L * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) :=
  local_pair_bound_of_moment (fun n f => (hl.2 n f).1) (exists_local_even_bound he hβ hR hl)
theorem local_single_bound_of_moment (hi : ∀ (n : ℕ) (f : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure) (hm : HasLocalMoment μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field N → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M : ℝ), 0 < r → r ≤ 1 → 0 ≤ M → ∀ f : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, r < ‖y-x‖ → f y = 0) →
      |∫ ω, ω f * H ω ∂μ.toMeasure| ≤
        D * r^2 * M * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) := by
  obtain ⟨C,hC,hbound⟩ := hm 1
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro H hH x r M hr hr₁ hM f hf hsf
  have hs₂ : Integrable (fun ω : Field N => (ω f)^2) μ.toMeasure := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      hi 2 (fun _ => f)
  refine (abs_integral_mul_le_sqrt hs₂ hH).trans (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _))
  have hb := hbound x r M hr hM f hf hsf
  rw [Nat.mul_one,pow_one] at hb
  have hs : r^5 * M^2 ≤ (r^2 * M)^2 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr₁ (by norm_num)) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left hs hC.le))).trans_eq ?_
  rw [Real.sqrt_mul hC.le,Real.sqrt_sq (by positivity),mul_assoc]


theorem exists_local_single_bound (he : InfraredControl β ν) (hβ : 0 < β)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Field N → ℝ), Integrable (fun ω => (H ω)^2) μ.toMeasure →
      ∀ (x : Point 2) (r M : ℝ), 0 < r → r ≤ 1 → 0 ≤ M → ∀ f : SpinTest N,
      (∀ y, ‖f y‖ ≤ M) → (∀ y, r < ‖y-x‖ → f y = 0) →
      |∫ ω, ω f * H ω ∂μ.toMeasure| ≤
        D * r^2 * M * Real.sqrt (∫ ω, (H ω)^2 ∂μ.toMeasure) :=
  local_single_bound_of_moment (fun n f => (hl.2 n f).1) (exists_local_even_bound he hβ hR hl)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
