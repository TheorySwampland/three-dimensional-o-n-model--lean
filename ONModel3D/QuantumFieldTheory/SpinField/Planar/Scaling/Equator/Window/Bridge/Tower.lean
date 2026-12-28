module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Reading
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Expose further spins while holding the complete Gaussian
output fixed. Conditional averaging removes the extra pins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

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

variable {D : Finset I} {F : (I → Spin 2) → ℝ}

omit [Fintype I] in
private theorem double_splice (h : S ⊆ D) (η τ : I → Spin 2) :
    splice S (splice D τ η) ξ = splice D τ (splice S η ξ) := by
  funext i
  by_cases hi : i ∈ S
  · simp [splice,hi,h hi]
  simp [splice,hi]

private theorem refine_integral (h : S ⊆ D) (hf : Continuous F) :
    (∫ η, F (splice S η ξ) * A.full g y (splice S η ξ) ∂LeeYang.prior I 2) =
      ∫ η, A.forecast g D (splice S η ξ) y F * A.evidence g D (splice S η ξ,y)
        ∂LeeYang.prior I 2 := by
  have hs : Continuous (fun η => splice S η ξ) :=
    (continuous_splice S).comp (continuous_id.prodMk continuous_const)
  have hw : Continuous (A.full g y) := A.full_at g y
  rw [← average_splice D (F := fun η => F (splice S η ξ) * A.full g y (splice S η ξ))
    ((hf.comp hs).mul (hw.comp hs))]
  simp only [double_splice S ξ h, A.forecast_mul]

theorem forecast_tower (h : S ⊆ D) (hf : Continuous F) :
    A.forecast g S ξ y (fun σ => A.forecast g D σ y F) = A.forecast g S ξ y F := by
  have H := A.forecast_at g D y hf
  apply mul_right_cancel₀ (A.evidence_pos g S (ξ,y)).ne'
  rw [A.forecast_mul,A.forecast_mul,A.refine_integral g S ξ y h H,
    A.refine_integral g S ξ y h hf]
  have he (η) : A.forecast g D η y (fun σ => A.forecast g D σ y F) = A.forecast g D η y F := by
    rw [forecast]
    simp only [A.forecast_splice,integral_const,probReal_univ,one_smul]
  simp only [he]

theorem forecast_integral (hf : Continuous F) :
    (∫ ξ, A.forecast g S ξ y F * A.evidence g S (ξ,y) ∂LeeYang.prior I 2) =
      ∫ σ, F σ * A.full g y σ ∂LeeYang.prior I 2 := by
  have hw : Continuous (A.full g y) := A.full_at g y
  simp only [A.forecast_mul]
  exact average_splice S (hf.fun_mul hw)

theorem forecast_pow_le {p : ℕ} (hp : Even p) (hf : Continuous F) :
    A.forecast g S ξ y F ^ p ≤ A.forecast g S ξ y (fun σ => F σ ^ p) := by
  have hc : Continuous (fun η => F (splice S η ξ)) :=
    hf.comp ((continuous_splice S).comp (continuous_id.prodMk continuous_const))
  exact (hp.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow p).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc.pow p).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem power_fiber {p : ℕ} (hp : Even p) (h : S ⊆ D) (hf : Continuous F) :
    (∫ ξ, A.forecast g S ξ y F ^ p * A.evidence g S (ξ,y) ∂LeeYang.prior I 2) ≤
      ∫ ξ, A.forecast g D ξ y F ^ p * A.evidence g D (ξ,y) ∂LeeYang.prior I 2 := by
  let G : (I → Spin 2) → ℝ := fun ξ => A.forecast g D ξ y F ^ p
  have hg : Continuous G := (A.forecast_at g D y hf).pow p
  have he : Continuous (fun ξ => A.evidence g S (ξ,y)) :=
    (A.evidence_continuous g S).comp (show Continuous (fun σ : I → Spin 2 => (σ,y)) by fun_prop)
  have hw : Continuous (A.full g y) := A.full_at g y
  refine le_trans (b := ∫ ξ, A.forecast g S ξ y G *
    A.evidence g S (ξ,y) ∂LeeYang.prior I 2) ?_ (le_of_eq ?_)
  · refine integral_mono
      ((((A.forecast_at g S y hf).pow p).mul he).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((A.forecast_at g S y hg).mul he).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro ξ
    refine mul_le_mul_of_nonneg_right ?_ (A.evidence_pos g S _).le
    have hJ := A.forecast_pow_le g S ξ y hp (A.forecast_at g D y hf)
    rw [A.forecast_tower g S ξ y h hf] at hJ
    exact hJ
  rw [A.forecast_integral g S y hg, ← average_splice D (hg.fun_mul hw)]
  simp only [G,A.forecast_splice,integral_const_mul,A.evidence_eq]

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
