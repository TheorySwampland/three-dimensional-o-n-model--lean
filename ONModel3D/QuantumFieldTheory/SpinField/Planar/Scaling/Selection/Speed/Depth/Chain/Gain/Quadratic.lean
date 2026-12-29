module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Count
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Summing the pair bounds across one cutoff shell controls
the weighted second moment and hence the weighted first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory
open Equator.Window.Prediction (gap)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

private theorem compact_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem quadratic (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → ℝ) (Y : Site → Ω → ℝ)
    (w : Site → ℝ) {m n : ℕ} {i : Site} {W D C : ℝ} (ha : Continuous A)
    (hy : ∀ j ∈ shell m i n, Continuous (Y j))
    (hw : ∀ j ∈ shell m i n, |w j| ≤ W / ((n:ℝ)+1)) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hb : ∀ j ∈ shell m i n, ∀ k ∈ shell m i n,
      |∫ σ, A σ * (Y j σ * Y k σ) ∂μ| ≤ D * (((gap j k:ℝ)+1)^2)⁻¹)
    (hC : (∑ j ∈ shell m i n, ∑ k ∈ shell m i n, (((gap j k:ℝ)+1)^2)⁻¹) ≤
      C*((n:ℝ)+1)^4) :
    (∫ σ, A σ * (∑ j ∈ shell m i n, w j * Y j σ)^2 ∂μ) ≤
      W^2 * D * C * ((n:ℝ)+1)^2 := by
  let S := shell m i n
  let R : ℝ := (n:ℝ)+1
  let F (j k : Site) (σ : Ω) := (w j*w k) * (A σ * (Y j σ * Y k σ))
  let K (j k : Site) := (((gap j k:ℝ)+1)^2)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hWR : 0 ≤ W/R := div_nonneg hW hR.le
  have hc (j : Site) (hj : j ∈ S) (k : Site) (hk : k ∈ S) : Continuous (F j k) :=
    continuous_const.mul (ha.mul ((hy j hj).mul (hy k hk)))
  have he (σ : Ω) :
      A σ * (∑ j ∈ S, w j * Y j σ)^2 = ∑ j ∈ S, ∑ k ∈ S, F j k σ := by
    rw [pow_two,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by dsimp [F]; ring
  calc
    _ = ∫ σ, ∑ j ∈ S, ∑ k ∈ S, F j k σ ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = ∑ j ∈ S, ∑ k ∈ S, ∫ σ, F j k σ ∂μ := by
      rw [integral_finsetSum S fun j hj =>
        compact_integrable μ (continuous_finsetSum S fun k hk => hc j hj k hk)]
      exact Finset.sum_congr rfl fun j hj =>
        integral_finsetSum S fun k hk => compact_integrable μ (hc j hj k hk)
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ((W/R)^2 * D) * K j k := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
      rw [show (∫ σ, F j k σ ∂μ) = (w j*w k)*(∫ σ, A σ * (Y j σ * Y k σ) ∂μ) from
        integral_const_mul _ _]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      calc
        _ ≤ ((W/R)*(W/R))*(D*K j k) :=
          mul_le_mul (mul_le_mul (hw j hj) (hw k hk) (abs_nonneg _) hWR)
            (hb j hj k hk) (abs_nonneg _) (mul_nonneg hWR hWR)
        _ = _ := by ring
    _ = ((W/R)^2 * D) * (∑ j ∈ S, ∑ k ∈ S, K j k) := by simp only [Finset.mul_sum]
    _ ≤ ((W/R)^2 * D) * (C*R^4) :=
      mul_le_mul_of_nonneg_left hC (mul_nonneg (sq_nonneg _) hD)
    _ = _ := by change _ = W^2 * D * C * R^2; field_simp

theorem weighted_first (μ : Measure Ω) [IsFiniteMeasure μ] (A Y : Ω → ℝ)
    {p q : ℝ} (ha : Continuous A) (hy : Continuous Y) (h : ∀ σ, 0 ≤ A σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : (∫ σ, A σ ∂μ) ≤ p)
    (h₂ : (∫ σ, A σ * (Y σ)^2 ∂μ) ≤ p*q^2) :
    (∫ σ, A σ * |Y σ| ∂μ) ≤ p*q := by
  let f (σ : Ω) := Real.sqrt (A σ)
  let g (σ : Ω) := Real.sqrt (A σ) * |Y σ|
  have hf : Integrable (fun σ => (f σ)^2) μ := compact_integrable μ (ha.sqrt.pow 2)
  have hg : Integrable (fun σ => (g σ)^2) μ :=
    compact_integrable μ ((ha.sqrt.mul hy.abs).pow 2)
  have hfg (σ : Ω) : f σ * g σ = A σ * |Y σ| := by
    dsimp [f,g]
    rw [← mul_assoc,Real.mul_self_sqrt (h σ)]
  have hfsq (σ : Ω) : (f σ)^2 = A σ := Real.sq_sqrt (h σ)
  have hgsq (σ : Ω) : (g σ)^2 = A σ * (Y σ)^2 := by
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (h σ),sq_abs]
  have hs := abs_integral_mul_le_sqrt hf hg
  simp only [hfg,hfsq,hgsq] at hs
  calc
    _ ≤ _ := (le_abs_self _).trans hs
    _ ≤ Real.sqrt p * Real.sqrt (p*q^2) :=
      mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hp,Real.sqrt_sq hq,← mul_assoc,Real.mul_self_sqrt hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
