module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Forms of the entropy cost for direct use at one time. The scale
`y = t √s` balances the entropy loss and the radial correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open MeasureTheory PhaseDiagram Leaf

variable {E : Type} [Fintype E] {s y : ℝ}

theorem integral_probe_mul {V : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (u v : E → V) {α : Side E → ℝ} (ha : 0 ≤ α) (hs : 0 < s) (hy : 0 < y)
    (hy' : y < 1/4) (b : Bool) {l : (Side E → ℝ) → Side E → ℝ}
    (hl : ∀ T, Pos T → ∀ i, |l T i| ≤ 1) :
    (∫⁻ T in {T : Side E → ℝ | Pos T}, ∫⁻ x, ENNReal.ofReal (base u v α s T x) *
      ENNReal.ofReal (Real.exp (probe u v α s y b (l T) T x)) ∂XY.product (Vertex V E)) ≤
    ∫⁻ T in {T : Side E → ℝ | Pos T}, ∫⁻ x, ENNReal.ofReal (base u v α s T x)
      ∂XY.product (Vertex V E) := by
  simp only [lintegral_base, ← ENNReal.ofReal_mul (base_pos u v α s _ _).le]
  exact integral_probe u v ha hs hy hy' b hl

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {H T : Ω → Side E → ℝ} {r : Ω → Γ} {m τ : Γ → Side E → ℝ} {K B t : ℝ}
  {ν μ : Measure Ω} [IsProbabilityMeasure ν]

theorem Reads.square_of_raw (h : Reads ν r H m) (he : Entropy ν μ B) (hs : 0 < s)
    (hy : 0 < y) (hy' : y < 1/4) (ht : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    (hm : Tests μ r H T s y) (hK : 0 ≤ K) (hτ : Measurable τ)
    (hr : ∀ᵐ ω ∂ν, τ (r ω) = T ω) (hk : ∀ᵐ ω ∂ν, ∀ i, |H ω i| ≤ K * T ω i) :
    y * (∫ ω, ∑ i, (m (r ω) i / T ω i)^2 ∂ν) ≤
      2*K*(3 * B + 64 * (Fintype.card (Side E) : ℝ) * y^2 / s) := by
  refine h.square he hs hy hy' ht hm hK ?_
  filter_upwards [ht,h.bound hτ hr hk] with ω hT hM i
  have hp : 0 < T ω i := lt_of_lt_of_le (by norm_num) (hT i).1
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact hM i

private theorem scaled {F c : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : t * √s * F ≤ c * (3 * (B * t^2) + 64 * (Fintype.card (Side E) : ℝ) * (t*√s)^2 / s)) :
    F ≤ c * (3 * B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s := by
  apply le_of_mul_le_mul_left _ (mul_pos ht (Real.sqrt_pos.mpr hs))
  refine h.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hs.le]
  field_simp

theorem Reads.absolute_rate (h : Reads ν r H m) (he : Entropy ν μ (B*t^2)) (hs : 0 < s)
    (ht : 0 < t) (hy : t*√s < 1/4) (hT : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    (hm : Tests μ r H T s (t*√s)) :
    (∫ ω, ∑ i, |m (r ω) i| ∂ν) ≤ (3 * B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s := by
  have hh := h.absolute he hs (mul_pos ht (Real.sqrt_pos.mpr hs)) hy hT hm
  simpa only [one_mul] using scaled (E := E) (B := B) (c := 1) hs ht
    (by simpa only [one_mul] using hh :
      t * √s * (∫ ω, ∑ i, |m (r ω) i| ∂ν) ≤ 1 *
        (3 * (B*t^2) + 64 * (Fintype.card (Side E) : ℝ) * (t*√s)^2 / s))

theorem Reads.square_rate (h : Reads ν r H m) (he : Entropy ν μ (B*t^2)) (hs : 0 < s)
    (ht : 0 < t) (hy : t*√s < 1/4) (hT : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    (hm : Tests μ r H T s (t*√s)) (hK : 0 ≤ K) (hτ : Measurable τ)
    (hr : ∀ᵐ ω ∂ν, τ (r ω) = T ω) (hk : ∀ᵐ ω ∂ν, ∀ i, |H ω i| ≤ K * T ω i) :
    (∫ ω, ∑ i, (m (r ω) i / T ω i)^2 ∂ν) ≤
      2*K*(3 * B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s :=
  scaled hs ht (h.square_of_raw he hs (mul_pos ht (Real.sqrt_pos.mpr hs)) hy hT hm hK hτ hr hk)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
