module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Average
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Exponential averaging over a finite palette and a conditional update -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

open LayerBridge.Surface (Updates)

theorem jensen_colors (g : Color → ℝ) :
    Real.exp (colors⁻¹ * ∑ c, g c) ≤ colors⁻¹ * ∑ c, Real.exp (g c) := by
  have he : ∑ _c : Color, colors⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ colors_pos.ne'
  have h := convexOn_exp.map_sum_le (p := g) (fun _ _ => (inv_pos.mpr colors_pos).le)
    he (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,← Finset.mul_sum] using h

variable {μ : Law} {D : Finset Site} {X : SpinConfiguration 2 → ℝ}
    {Y : Color → SpinConfiguration 2 → ℝ}

theorem jensen_update (μ : Law) (hc : ∀ c, Continuous (Y c))
    {x : ℝ} (hx : x ≤ colors⁻¹ * ∑ c, ∫ τ, Y c τ ∂μ.toMeasure) :
    Real.exp x ≤ colors⁻¹ * ∑ c, ∫ τ, Real.exp (Y c τ) ∂μ.toMeasure := by
  refine (Real.exp_le_exp.mpr hx).trans ((jensen_colors _).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (inv_pos.mpr colors_pos).le))
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (integrable μ (hc c))
      (integrable μ (hc c).rexp)

theorem jensen (hu : Updates betaChi D μ)
    (hx : Continuous X) (hy : ∀ c, Continuous (Y c))
    (hs : ∀ σ, X σ ≤ colors⁻¹ * ∑ c, ∫ τ, Y c τ ∂(updateLaw betaChi D σ).toMeasure)
    (hb : ∀ c, (∫ τ, Real.exp (Y c τ) ∂μ.toMeasure) ≤ L) :
    (∫ σ, Real.exp (X σ) ∂μ.toMeasure) ≤ L := by
  let Z (c : Color) (σ : SpinConfiguration 2) :=
    ∫ τ, Real.exp (Y c τ) ∂(updateLaw betaChi D σ).toMeasure
  have hi (c) : Integrable (Z c) μ.toMeasure :=
    hu.integrable (integrable μ (hy c).rexp)
  have hm (c) : (∫ σ, Z c σ ∂μ.toMeasure) ≤ L :=
    (hu.integral (integrable μ (hy c).rexp)).symm.trans_le (hb c)
  refine (integral_mono (integrable μ hx.rexp)
    ((integrable_finsetSum Finset.univ (fun c _ => hi c)).const_mul colors⁻¹)
    (fun σ => jensen_update _ hy (hs σ))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun c _ => hi c)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hm c))
    (inv_pos.mpr colors_pos).le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ colors_pos.ne' L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
