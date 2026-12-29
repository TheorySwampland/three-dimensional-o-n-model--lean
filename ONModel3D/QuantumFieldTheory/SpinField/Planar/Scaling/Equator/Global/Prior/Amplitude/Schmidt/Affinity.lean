module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Product
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first Schmidt weight and the relative entropy

The square roots of the cell probabilities test the first weight. The mean of
the amplitude is the affinity of the joint law with the product law. It is
bounded below by the exponential of minus half the relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Matrix Real

section Root

variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : X → ι} {r : Y → κ} {K : X → Y → ℝ}

def root (μ : Measure X) (q : X → ι) (i : ι) : ℝ := √(μ.real (q ⁻¹' {i}))

theorem root_unit (hq : Measurable q) : root μ q ⬝ᵥ root μ q = 1 := sum_root_sq hq

theorem root_compress (hq : Measurable q) (hr : Measurable r)
    (hK : Integrable (fun z : X × Y => K z.1 z.2) (μ.prod ν)) :
    root μ q ⬝ᵥ compress μ ν q r K *ᵥ root ν r = ∫ z, K z.1 z.2 ∂(μ.prod ν) := by
  rw [← pair_outer,← sum_cells (hq.prodMap hr) hK,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [compress_eq hK,← root_mul_cell,preimage_pair,measureReal_prod_prod,
    Real.sqrt_mul measureReal_nonneg,mul_comm]
  rfl

end Root

section Close

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem form_sq_le (M : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (a ⬝ᵥ M *ᵥ b)^2 ≤ pair M M * ((a ⬝ᵥ a) * (b ⬝ᵥ b)) := by
  rw [← pair_outer]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
    (fun z => M z.1 z.2) (fun z => a z.1 * b z.2)
  simp only [Fintype.sum_prod_type] at h
  refine h.trans_eq ?_
  congr 1
  · simp only [pair,sq]
  simp only [dotProduct,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A normalized pair tests the first weight, up to the distance of two matrices. -/
theorem first_loss {G K : Matrix ι κ ℝ} {δ B D : ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hδ : 0 ≤ δ) (hG : pair (G - K) (G - K) ≤ δ^2)
    (hB : a ⬝ᵥ K *ᵥ b = B) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1) (hD : 1 - B^2 ≤ D) :
    1 - (a ⬝ᵥ G *ᵥ b)^2 ≤ min 1 (D + 2*δ) := by
  refine le_min (by linarith only [sq_nonneg (a ⬝ᵥ G *ᵥ b)]) ?_
  have h := form_sq_le (G - K) a b
  rw [ha,hb,mul_one,mul_one,sub_mulVec,dotProduct_sub,hB] at h
  have hl := (abs_le_of_sq_le_sq' (h.trans hG) hδ).1
  rcases le_total δ B with hd | hd
  · have hs : (B-δ)^2 ≤ (a ⬝ᵥ G *ᵥ b)^2 :=
      pow_le_pow_left₀ (by linarith only [hd]) (by linarith only [hl]) 2
    nlinarith only [hs,hD,mul_nonneg hδ (sub_nonneg.mpr hB₁),sq_nonneg δ]
  nlinarith only [hD,hd,hB₀,hB₁,hδ,sq_nonneg (a ⬝ᵥ G *ᵥ b),mul_nonneg hB₀ (sub_nonneg.mpr hB₁)]

end Close

section Affinity

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {ψ : Ω → ℝ} {L : ℝ}

theorem log_square_bound {x : ℝ} (hx : 0 ≤ x) (hL : x ≤ L) :
    |x^2 * log (x^2)| ≤ 1 + L^2 * L^2 := by
  have h2 : x^2 ≤ L^2 := pow_le_pow_left₀ hx hL 2
  have h0 := sq_nonneg x
  have hn : -(x^2 * log (x^2)) ≤ 1 := by
    have h := Real.negMulLog_le_one_sub_self h0
    rw [Real.negMulLog,neg_mul] at h
    linarith only [h,h0]
  have hu : x^2 * log (x^2) ≤ L^2 * L^2 :=
    (mul_le_mul_of_nonneg_left (log_le_self h0) h0).trans (mul_le_mul h2 h2 h0 (sq_nonneg L))
  rw [abs_le]
  constructor <;> linarith only [hn,hu,mul_nonneg (sq_nonneg L) (sq_nonneg L)]

theorem affinity (hm : Measurable ψ) (h0 : ∀ z, 0 ≤ ψ z) (hL : ∀ z, ψ z ≤ L)
    (h1 : ∫ z, ψ z ^ 2 ∂m = 1) :
    0 ≤ ∫ z, ψ z ∂m ∧ ∫ z, ψ z ∂m ≤ 1 ∧
      1 - (∫ z, ψ z ∂m)^2 ≤ ∫ z, ψ z ^ 2 * log (ψ z ^ 2) ∂m := by
  have hi : Integrable ψ m := integrable_bounded hm fun z => by rw [abs_of_nonneg (h0 z)]; exact hL z
  have hs : Integrable (fun z => ψ z ^ 2) m := integrable_bounded (hm.pow_const 2) fun z => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h0 z) (hL z) 2
  have hl : Integrable (fun z => ψ z ^ 2 * log (ψ z ^ 2)) m :=
    integrable_bounded ((hm.pow_const 2).mul (hm.pow_const 2).log)
      fun z => log_square_bound (h0 z) (hL z)
  have hB₀ : 0 ≤ ∫ z, ψ z ∂m := integral_nonneg h0
  have hB₁ : ∫ z, ψ z ∂m ≤ 1 := by
    have h := square_integral_le hi hs
    rw [h1,probReal_univ,mul_one] at h
    exact (sq_le_one_iff₀ hB₀).mp h
  refine ⟨hB₀,hB₁,?_⟩
  set D := ∫ z, ψ z ^ 2 * log (ψ z ^ 2) ∂m with hD
  have hp (z : Ω) : exp (-(D/2)) * ((1 + D/2) * ψ z ^ 2 - (ψ z ^ 2 * log (ψ z ^ 2)) / 2) ≤ ψ z := by
    rcases (h0 z).eq_or_lt with hz | hz
    · simp [← hz]
    have he := add_one_le_exp (D/2 - log (ψ z))
    have hx : exp (-(D/2)) * exp (D/2 - log (ψ z)) = (ψ z)⁻¹ := by
      rw [← exp_add,show -(D/2) + (D/2 - log (ψ z)) = -log (ψ z) by ring,exp_neg,exp_log hz]
    have hq := mul_le_mul_of_nonneg_left he (exp_pos (-(D/2))).le
    rw [hx] at hq
    have hf := mul_le_mul_of_nonneg_left hq (sq_nonneg (ψ z))
    have hr : ψ z ^ 2 * (ψ z)⁻¹ = ψ z := by rw [sq,mul_assoc,mul_inv_cancel₀ hz.ne',mul_one]
    rw [hr] at hf
    refine le_trans (le_of_eq ?_) hf
    rw [log_pow]
    push_cast
    ring
  have hb := integral_mono (((hs.const_mul (1+D/2)).sub (hl.div_const 2)).const_mul _) hi hp
  have hq : (∫ z, ((1+D/2) * ψ z ^ 2 - (ψ z ^ 2 * log (ψ z ^ 2)) / 2) ∂m) = 1 := by
    rw [integral_sub (hs.const_mul _) (hl.div_const 2),integral_const_mul,integral_div,h1,← hD]
    ring
  rw [integral_const_mul] at hb
  change exp (-(D/2)) * (∫ z, ((1+D/2) * ψ z ^ 2 - (ψ z ^ 2 * log (ψ z ^ 2)) / 2) ∂m) ≤ _ at hb
  rw [hq,mul_one] at hb
  have hsq := pow_le_pow_left₀ (exp_pos _).le hb 2
  rw [← exp_natCast_mul] at hsq
  have hc : ((2:ℕ):ℝ) * -(D/2) = -D := by push_cast; ring
  rw [hc] at hsq
  linarith only [hsq,add_one_le_exp (-D)]

end Affinity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
