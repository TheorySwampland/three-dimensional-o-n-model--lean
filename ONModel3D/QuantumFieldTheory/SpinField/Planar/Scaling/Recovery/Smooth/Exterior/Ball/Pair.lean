module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Convergence
public import Mathlib.Probability.Moments.Variance
import MaximalCorrelation.Covariance

/-!
# A two-sided second-moment covariance bound

The coefficient is unchanged by passing to a dominated limit or by
reading the two functions after a common measurable map.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open MeasureTheory ProbabilityTheory Filter
open QFTInfra.LatticeMaximalCorrelation (covariance_sq_le)
open scoped Topology

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {X Y : Ω → ℝ} {C D : ℝ}

def Cross (μ : Measure Ω) (X Y : Ω → ℝ) (C : ℝ) : Prop :=
  |covariance X Y μ| ≤ C * Real.sqrt ((∫ ω, X ω ^ 2 ∂μ) * ∫ ω, Y ω ^ 2 ∂μ)

theorem Cross.mono (h : Cross μ X Y C) (hc : C ≤ D) : Cross μ X Y D :=
  le_trans h (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

theorem Cross.swap (h : Cross μ X Y C) : Cross μ Y X C := by
  rw [Cross,covariance_comm,mul_comm (∫ ω, Y ω ^ 2 ∂μ)]
  exact h

theorem Cross.map_iff {F : Ω → Λ} {x y : Λ → ℝ} (hF : Measurable F)
    (hx : Measurable x) (hy : Measurable y) :
    Cross (μ.map F) x y C ↔ Cross μ (x ∘ F) (y ∘ F) C := by
  rw [Cross, covariance_map hx.aestronglyMeasurable hy.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable (hx.pow_const 2).aestronglyMeasurable,
    integral_map hF.aemeasurable (hy.pow_const 2).aestronglyMeasurable]
  rfl

theorem Cross.limit {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → Measure Ω}
    {u v : ι → Ω → ℝ} (h : ∀ᶠ i in l, Cross (ρ i) (u i) (v i) C)
    (hc : Tendsto (fun i => covariance (u i) (v i) (ρ i)) l (𝓝 (covariance X Y μ)))
    (hu : Tendsto (fun i => ∫ ω, u i ω ^ 2 ∂ρ i) l (𝓝 (∫ ω, X ω ^ 2 ∂μ)))
    (hv : Tendsto (fun i => ∫ ω, v i ω ^ 2 ∂ρ i) l (𝓝 (∫ ω, Y ω ^ 2 ∂μ))) :
    Cross μ X Y C :=
  le_of_tendsto_of_tendsto hc.abs ((hu.mul hv).sqrt.const_mul _) h

variable [IsProbabilityMeasure μ]

theorem Cross.of_variance (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hc : 0 ≤ C)
    (h : |covariance X Y μ| ≤ C * Real.sqrt (variance X μ * variance Y μ)) :
    Cross μ X Y C :=
  h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (variance_le_expectation_sq hx.aestronglyMeasurable)
      (variance_le_expectation_sq hy.aestronglyMeasurable) (variance_nonneg _ _)
      ((variance_nonneg _ _).trans (variance_le_expectation_sq hx.aestronglyMeasurable)))) hc)

theorem Cross.one (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) : Cross μ X Y 1 := by
  apply Cross.of_variance hx hy zero_le_one
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact covariance_sq_le hx hy)

theorem Cross.dominated {F G : Ω → ℝ} {u v : ℕ → Ω → ℝ}
    (hu : Controlled μ X F u) (hv : Controlled μ Y G v)
    (h : ∀ n, Cross μ (u n) (v n) C) : Cross μ X Y C :=
  Cross.limit (.of_forall h) (hu.cross hv) hu.second hv.second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
