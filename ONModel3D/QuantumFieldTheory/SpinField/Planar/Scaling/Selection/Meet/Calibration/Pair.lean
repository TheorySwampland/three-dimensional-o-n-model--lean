module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibrate by the true two-point function. Pair the two disjoint
sphere representatives in the probability law and use their odd gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g p q : Ω → ℝ} {u b Δ σ r ℓ K L ε : ℝ}

private theorem compare (hk : 0 ≤ K) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hp : Second μ p K) (hq : Second μ q K)
    (hf : Second μ (f-p) (K*ε)) (hg : Second μ (g-q) (K*ε)) :
    |(∫ x, f x*g x ∂μ) - ∫ x, p x*q x ∂μ| ≤ 3*K^2*ε := by
  have h₀ := mul_nonneg hk he
  have h₁ : Second μ g (2*K) := by
    have hc : K*ε+K ≤ 2*K := by linarith only [mul_le_of_le_one_right hk hu]
    simpa only [sub_add_cancel] using enlarge (add hg hq h₀ hk) (add_nonneg h₀ hk) hc
  have h₂ : MemLp f 2 μ := by simpa only [sub_add_cancel] using hf.1.add hp.1
  have h₃ := pairing hf h₁ h₀ (by positivity)
  have h₄ := pairing hp hg hk h₀
  have H := integral_sub (h₂.integrable_mul h₁.1) (hp.1.integrable_mul h₁.1)
  have H' := integral_sub (hp.1.integrable_mul h₁.1) (hp.1.integrable_mul hq.1)
  simp only [Pi.mul_apply, ← sub_mul, ← mul_sub] at H H'
  refine (abs_sub_le _ (∫ x, p x * g x ∂μ) _).trans ?_
  rw [← H, ← H']
  exact (add_le_add h₃ h₄).trans_eq (by ring)

theorem ratio_pair (hb : 0 < b) (hk : 0 ≤ K) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hp : Second μ p K) (hq : Second μ q K)
    (hf : Second μ (b⁻¹ • f - p) (K*ε)) (hg : Second μ (b⁻¹ • g - q) (K*ε))
    (h₀ : |(∫ x, p x*q x ∂μ) - 1| ≤ L*ε)
    (hs : (3*K^2+L)*ε ≤ 1/2) (hr : u = ∫ x, f x*g x ∂μ) :
    Ratio (√u) b ((3*K^2+L)*ε) := by
  have hm : u/b^2 = ∫ x, (b⁻¹ • f) x * (b⁻¹ • g) x ∂μ := by
    rw [hr, div_eq_inv_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul, ← inv_pow]
    ring
  apply root hb hs
  rw [hm, add_mul]
  exact (abs_sub_le _ (∫ x, p x*q x ∂μ) _).trans
    (add_le_add (compare hk he hu hp hq hf hg) h₀)

/-- Price of the two high sectors and rounding one displacement. -/
def pairCost (K L : ℝ) := 3*K^2 + 64*L

/-- The true pair is evaluated using two disjoint interior readings,
both propagated through the odd spectral decomposition. -/
structure ReferencePair (μ : Measure Ω) (u r ℓ Δ σ K L : ℝ) : Prop where
  dimension : 0 ≤ 2*Δ
  upper : 2*Δ ≤ 3
  gap : 0 < σ
  small : σ ≤ 1
  rounding : 0 ≤ L
  distance : L*r ≤ 1/2
  pair : ∃ (f g p q : Ω → ℝ) (d : ℝ), Projection μ f p r ℓ Δ σ K ∧
    Projection μ g q r ℓ Δ σ K ∧ u = (∫ x, f x*g x ∂μ) ∧
    (∫ x, p x*q x ∂μ) = d ^ (-(2*Δ)) ∧ |d-1| ≤ L*r

/-- The two-point normalization including its relative error. -/
theorem ReferencePair.ratio (h : ReferencePair μ u r ℓ Δ σ K L)
    (hs : pairCost K L * r ^ σ ≤ 1/2) :
    Ratio (√u) (ℓ*r^Δ) (pairCost K L * r ^ σ) := by
  obtain ⟨f,g,p,q,d,hp,hq,he,h₀,hd⟩ := h.pair
  have hb := mul_pos hp.leading (Real.rpow_pos_of_pos hp.scale Δ)
  refine ratio_pair hb hp.budget (Real.rpow_nonneg hp.scale.le σ)
    (Real.rpow_le_one hp.scale.le hp.upper h.gap.le)
    hp.point hq.point hp.error hq.error ?_ hs he
  rw [h₀, mul_assoc]
  have hr : r ≤ r ^ σ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp.scale hp.upper h.small
  exact (kernel h.dimension h.upper (hd.trans h.distance)).trans (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hr h.rounding)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
