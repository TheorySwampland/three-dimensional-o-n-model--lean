module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Signal
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Averaging the pointwise Fisher estimate in the true output reference
costs the root loss at the input. The perturbation may be chosen separately
for each pair of priors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory
open Relay (loss)
open scoped Real

variable {Z X : Type} [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure Z} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : Z → ℝ} {k r : Z → X → ℝ} {m g : Z → Fin 2 → ℝ} {b : X → Fin 2 → ℝ}
    {c B e ε : ℝ}

/-- The response of a density kernel along a perturbation of the input law. -/
def response (ρ : Measure Z) (μ : Measure X) (v : Z → ℝ) (k : Z → X → ℝ) :=
  ∫ x, (∫ z, v z * k z x ∂ρ) ^ 2 / (∫ z, k z x ∂ρ) ∂μ

/-- The two coordinate responses of the magnetic channel. -/
def magnet (ρ : Measure Z) (v : Z → ℝ) (m : Z → Fin 2 → ℝ) :=
  ∑ i, (∫ z, v z * m z i ∂ρ) ^ 2

private theorem errors (hv : Continuous v) (hk : Continuous k.uncurry)
    (hr : Continuous r.uncurry) (he : ∀ᵐ z ∂ρ, loss μ (k z) (r z) ≤ ε) :
    Integrable (fun x => weighted ρ v (fun z => k z x) (fun z => r z x)) μ ∧
    (∫ x, weighted ρ v (fun z => k z x) (fun z => r z x) ∂μ) ≤ ε * ∫ z, v z ^ 2 ∂ρ := by
  let F := fun z x => v z ^ 2 * (√(k z x) - √(r z x)) ^ 2
  have hf : Continuous F.uncurry :=
    ((hv.comp continuous_fst).pow 2).mul ((hk.sqrt.sub hr.sqrt).pow 2)
  have hi : Integrable F.uncurry (ρ.prod μ) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ x, ∫ z, F z x ∂ρ ∂μ) ≤ _
  rw [← integral_integral_swap hi, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_left
    (((hv.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul ε)
  filter_upwards [he] with z hz
  change (∫ x, v z ^ 2 * (√(k z x) - √(r z x)) ^ 2 ∂μ) ≤ ε * v z ^ 2
  rw [integral_const_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

private theorem root_errors (hk : Continuous k.uncurry) (hr : Continuous r.uncurry)
    (he : ∀ᵐ z ∂ρ, loss μ (k z) (r z) ≤ ε) :
    Integrable (fun x => loss ρ (fun z => k z x) (fun z => r z x)) μ ∧
    (∫ x, loss ρ (fun z => k z x) (fun z => r z x) ∂μ) ≤ ε := by
  have h := errors (v := fun _ => 1) continuous_const hk hr he
  simpa only [weighted, loss, one_pow, one_mul, integral_const, probReal_univ, one_smul,
    mul_one] using h

/-- Square-response comparison for a two-coordinate trial. The loss
budget ε is on the squared Hellinger scale. No lower bound on the
marginal output density is used. -/
theorem square (hv : Continuous v) (hz : (∫ z, v z ∂ρ) = 0)
    (hk : Continuous k.uncurry) (hr : Continuous r.uncurry)
    (hm : ∀ i, Continuous fun z => m z i) (hpos : ∀ z x, 0 ≤ k z x)
    (hu : ∀ᵐ z ∂ρ, ∀ x, r z x ∈ Set.Icc (1 / 2) 2)
    (hl : ∀ᵐ z ∂ρ, loss μ (k z) (r z) ≤ ε)
    (hc : 0 < c) (hb : ∀ x i, |b x i| ≤ B)
    (ha : ∀ᵐ z ∂ρ, ∀ x, r z x = 1 + ∑ i, b x i * g z i)
    (he : ∀ᵐ z ∂ρ, ∀ i, |m z i - c * g z i| ≤ e) :
    response ρ μ v k ≤ 64 * (B / c) ^ 2 * magnet ρ v m +
      (100 * ε + 128 * (B / c) ^ 2 * e ^ 2) * ∫ z, v z ^ 2 ∂ρ := by
  let V := ∫ z, v z ^ 2 ∂ρ
  let L := 4 * (B / c) ^ 2 * magnet ρ v m + 8 * (B / c) ^ 2 * e ^ 2 * V
  have hv' : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hw, hw'⟩ := errors hv hk hr hl
  obtain ⟨hd, hd'⟩ := root_errors hk hr hl
  let F := fun x => weighted ρ v (fun z => k z x) (fun z => r z x)
  let G := fun x => loss ρ (fun z => k z x) (fun z => r z x)
  have hi : Integrable (fun x => 16 * L + 68 * F x) μ :=
    (integrable_const _).add (hw.const_mul 68)
  calc
    _ ≤ ∫ x, 16 * L + 68 * F x + 32 * V * G x ∂μ := by
      unfold response
      apply integral_mono_of_nonneg _ (hi.add (hd.const_mul _))
      · apply ae_of_all
        intro x
        have hk' : Continuous (fun z => k z x) :=
          hk.comp (continuous_id.prodMk continuous_const)
        have hr' : Continuous (fun z => r z x) :=
          hr.comp (continuous_id.prodMk continuous_const)
        apply (point hv hk' hr' (fun z => hpos z x) (hu.mono fun _ h => h x)).trans
        have hs := signal hv hz hr' hm hc (hb x) (ha.mono fun _ h => h x) he
        exact add_le_add_left (add_le_add_left
          (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 16)) _) _
      · exact ae_of_all _ fun _ => div_nonneg (sq_nonneg _)
          (integral_nonneg fun z => hpos z _)
    _ ≤ _ := by
      have hj : Integrable (fun x => 68 * F x) μ := hw.const_mul _
      have ht : Integrable (fun x => 32 * V * G x) μ := hd.const_mul _
      rw [integral_add hi ht, integral_add (integrable_const _) hj, integral_const_mul (68 : ℝ),
        integral_const_mul (32 * V), integral_const, probReal_univ, one_smul]
      change 16 * L + 68 * (∫ x, F x ∂μ) + 32 * V * (∫ x, G x ∂μ) ≤ _
      unfold L V F G
      linarith only [hw', mul_le_mul_of_nonneg_left hd' hv']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
