module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Comparison

/-! Concentration of the radius controls the error in replacing either
squared endpoint radius by the common squared magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open FixedCenter.Large.Charge (integrable_of_continuous)
open Stationary (law pair)

def error (N L : ℕ+) (β μ : ℝ) := ∫ s, |‖layerMean s‖^2 - μ^2| ∂law N L β

theorem error_nonneg (N L : ℕ+) (β μ : ℝ) : 0 ≤ error N L β μ :=
  integral_nonneg fun _ => abs_nonneg _

theorem square_lower (N L : ℕ+) (β μ : ℝ) :
    μ^2 - error N L β μ ≤ square N L β := by
  have h₀ : Integrable (fun s => ‖layerMean s‖^2) (law N L β) :=
    integrable_of_continuous _ (Direction.continuous_mean.norm.fun_pow 2)
  have h₁ : Integrable (fun s => |‖layerMean s‖^2 - μ^2|) (law N L β) :=
    (h₀.sub (integrable_const _)).abs
  unfold error square
  rw [sub_le_comm]
  have h := integral_mono ((integrable_const (μ^2)).sub h₀) h₁
    (fun s => by simp only [Pi.sub_apply]; rw [← abs_sub_comm]; exact le_abs_self _)
  simpa only [Pi.sub_apply,integral_sub (integrable_const _) h₀,integral_const,
    probReal_univ,one_smul] using h

theorem error_le (N L : ℕ+) (β : ℝ) (hμ : 0 < μ) :
    error N L β μ ≤ Real.sqrt ((1+μ)^2 *
      (∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β)) := by
  have hc : Continuous (fun s : Layer N L => |‖layerMean s‖^2-μ^2|) :=
    ((Direction.continuous_mean.norm.fun_pow 2).sub continuous_const).abs
  have hp := FixedCenter.Four.Elliptic.sq_integral_mul_le
    (hc.memLp_of_hasCompactSupport (μ := law N L β) (.of_compactSpace _)) (memLp_const (1 : ℝ))
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul] at hp
  apply (Real.le_sqrt (error_nonneg _ _ _ _) (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))).mpr
  refine hp.trans ?_
  rw [← integral_const_mul]
  have hd : Continuous (fun s : Layer N L => (‖layerMean s‖-μ)^2) :=
    (Direction.continuous_mean.norm.sub continuous_const).fun_pow 2
  apply integral_mono (integrable_of_continuous _ (hc.fun_pow 2))
    ((integrable_of_continuous _ hd).const_mul _)
  intro s
  dsimp only
  rw [sq_abs, show ‖layerMean s‖^2-μ^2 = (‖layerMean s‖+μ)*(‖layerMean s‖-μ) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Direction.mean_norm s) μ) 2) (sq_nonneg _)

theorem error_limit (hμ : 0 < μ) (h : Input N β ρ μ) :
    Tendsto (fun L => error N L β μ) widths (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun L => error_nonneg N L β μ) (fun L => error_le N L β hμ)
  simpa only [mul_zero,Real.sqrt_zero] using (h.radius.const_mul ((1+μ)^2)).sqrt

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
