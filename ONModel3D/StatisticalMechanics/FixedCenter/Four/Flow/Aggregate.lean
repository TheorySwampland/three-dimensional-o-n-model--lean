module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Product
import Mathlib.Tactic

/-! The error of the drift formula transfers to any family of densities
with a uniform second moment. The bound on that moment may depend on the
graph and on the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream MeasureTheory Filter

private theorem weighted {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f d : Ω → ℝ} {δ ε C : ℝ} (hd : MemLp d 2 μ) (hu : (∫ x, d x ^ 2 ∂μ) ≤ C)
    (hf : Ito.SecondMoment μ f (δ * ε)) (hδ : 0 < δ) (hc : δ * C ≤ ε) :
    Integrable (fun x => d x * f x) μ ∧ (∫ x, |d x * f x| ∂μ) ≤ ε := by
  have hi : Integrable (fun x => d x * f x) μ := hd.integrable_mul hf.mem
  refine ⟨hi, le_of_mul_le_mul_left ?_ (show 0 < 2 * δ by positivity)⟩
  have h₁ : Integrable (fun x => δ ^ 2 * d x ^ 2 + f x ^ 2) μ :=
    (hd.integrable_sq.const_mul _).add hf.mem.integrable_sq
  have he (x : Ω) : 2 * δ * |d x * f x| ≤ δ ^ 2 * d x ^ 2 + f x ^ 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (δ * |d x| - |f x|), sq_abs (f x),
      congrArg (δ ^ 2 * ·) (sq_abs (d x))]
  rw [← integral_const_mul]
  refine (integral_mono (hi.abs.const_mul _) h₁ he).trans ?_
  rw [integral_add (hd.integrable_sq.const_mul _) hf.mem.integrable_sq, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hc hδ.le, hf.le]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) {b K C ε : ℝ} (hb : 0 < b) (hK : b*K ≤ 1/8)
    (hC : 0 ≤ C) (hε : 0 < ε)
include hb hK hC hε

theorem eventually_weighted :
    ∀ᶠ n in atTop, ∀ d : World N V E (2*n) → ℝ,
      MemLp d 2 (G.law (2*n) (Ito.size b n)) →
      (∫ ω, d ω ^ 2 ∂G.law (2*n) (Ito.size b n)) ≤ C →
      Integrable (fun ω => d ω * restricted G t b K n ω) (G.law (2*n) (Ito.size b n)) ∧
      (∫ ω, |d ω * restricted G t b K n ω| ∂G.law (2*n) (Ito.size b n)) ≤ ε := by
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : δ * C ≤ ε := by
    have he : δ * (C + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,he]
  filter_upwards [eventually_restricted G t hb hK (mul_pos hδ hε)] with n hf d hd hu
  exact weighted hd hu hf hδ hc

theorem eventually_supported :
    ∀ᶠ n in atTop, ∀ d : World N V E (2*n) → ℝ,
      MemLp d 2 (G.law (2*n) (Ito.size b n)) →
      (∫ ω, d ω ^ 2 ∂G.law (2*n) (Ito.size b n)) ≤ C →
      (∀ᵐ ω ∂G.law (2*n) (Ito.size b n), d ω ≠ 0 → Bounded K ω.1) →
      Integrable (fun ω => d ω * error G t ω.1 b n ω.2) (G.law (2*n) (Ito.size b n)) ∧
      (∫ ω, |d ω * error G t ω.1 b n ω.2| ∂G.law (2*n) (Ito.size b n)) ≤ ε := by
  filter_upwards [eventually_weighted G t hb hK hC hε] with n he d hd hu hp
  have ha : (fun ω => d ω * restricted G t b K n ω) =ᵐ[G.law (2*n) (Ito.size b n)]
      (fun ω => d ω * error G t ω.1 b n ω.2) := by
    filter_upwards [hp] with ω hω
    by_cases h : d ω = 0
    · rw [h,zero_mul,zero_mul]
    rw [restricted_eq G t b (hω h)]
  obtain ⟨hi,hb'⟩ := he d hd hu
  exact ⟨hi.congr ha,(integral_congr_ae (ha.mono fun _ hh => congrArg abs hh)).symm.trans_le hb'⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
