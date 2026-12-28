module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! Transfer a prediction bound from a larger exact record to the
same Gaussian table with only the original exact spins. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)

variable {F : (I → Spin 2) → ℝ} {M : ℝ} {p : ℕ}

def value (F : (I → Spin 2) → ℝ) (z : (I → Spin 2) × (K → ℝ)) :=
  A.forecast g S z.1 z.2 F

def estimate (F : (I → Spin 2) → ℝ) (p : ℕ) :=
  ∫ z, A.value g S F z ^ p ∂(A.joint g S).toMeasure

theorem value_integrable (hf : Continuous F) (hb : ∀ σ, |F σ| ≤ M) (p : ℕ) :
    Integrable (fun z => A.value g S F z ^ p) (A.joint g S).toMeasure := by
  have hc : Continuous (A.value g S F) := A.forecast_cont g S hf
  refine Integrable.of_bound (hc.pow p).aestronglyMeasurable (M^p) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (A.forecast_bound g S _ _ hb) _

theorem estimate_mono {D : Finset I} (h : S ⊆ D) (hp : Even p)
    (hf : Continuous F) (hb : ∀ σ, |F σ| ≤ M) :
    A.estimate g S F p ≤ A.estimate g D F p := by
  let f (U : Finset I) (z : (I → Spin 2) × (K → ℝ)) := A.value g U F z ^ p
  have hm (U) : Measurable (f U) := ((A.forecast_cont g U hf).pow p).measurable
  have hu (U) (z) : |f U z| ≤ M^p := by
    unfold f
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (A.forecast_bound g U _ _ hb) _
  rw [estimate,estimate,A.average_reverse g S (hm S) (hu S),A.average_reverse g D (hm D) (hu D)]
  refine div_le_div_of_nonneg_right (integral_mono
    (A.weighted_integrable g S (hm S) (hu S)).integral_prod_right
    (A.weighted_integrable g D (hm D) (hu D)).integral_prod_right ?_) (vacuum_pos g 1).le
  intro y
  exact A.power_fiber g S y hp h hf

theorem estimate_bound (hp : Even p) (hf : Continuous F) (hb : ∀ σ, |F σ| ≤ M)
    {B : ℝ} (h : ∀ ξ, Window.Prediction.moment (hidden g S ξ).toMeasure (A.input S ξ)
      (fun η => F (splice S η ξ)) p ≤ B) :
    A.estimate g S F p ≤ B := by
  have hc : Continuous (A.value g S F) := A.forecast_cont g S hf
  have hu (z) : |A.value g S F z ^ p| ≤ M ^ p := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (A.forecast_bound g S _ _ hb) _
  rw [estimate, A.average_joint g S (F := fun z => A.value g S F z ^ p) (hc.pow p).measurable hu]
  have hp' (ξ) : (∫ y, A.value g S F (ξ,y)^p ∂A.reports g S ξ) ≤ B := by
    simpa only [Window.Prediction.moment, hp.pow_abs, Window.Prediction.mean, value,forecast,
      reports,posterior] using h ξ
  let f (ξ : I → Spin 2) := ∫ y, A.value g S F (ξ,y)^p ∂A.reports g S ξ
  have hn (ξ) : 0 ≤ f ξ := integral_nonneg fun _ => hp.pow_nonneg _
  have hr := norm_integral_le_of_norm_le_const (μ := (pins g S).toMeasure)
    (f := f) (C := B) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn ξ)]
      exact hp' ξ)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at hr
  exact (le_abs_self _).trans hr


theorem moment_joint (i j : Fin 2) (a b : I) (p : ℕ) :
    A.moment g S i j a b p =
      ∫ z, |A.cov g S z.1 z.2 i j a b|^p ∂(A.joint g S).toMeasure := by
  refine (A.average_joint g S (F := fun z => |A.cov g S z.1 z.2 i j a b| ^ p)
    (((A.cov_cont g S i j a b).abs.pow p).measurable)
    (M := 2^p) ?_).symm
  intro z
  rw [abs_pow,abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (A.cov_bound g S _ _ i j a b) _

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
