module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Phase
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! Dominated convergence for the approach to a pair of compactly
supported real-time field insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical MeasureTheory Filter Set QFTInfra.Foundation Complex
open Projection.Inversion (ordered orderedKernel plane)
open UniqueCFT.Diamond (minkowski)
open scoped Topology

variable {Δ c : ℝ} {f g : RealTest}

def probe (Δ c : ℝ) (f g : RealTest) (ε : ℝ) (p : Point 2 × Point 2) : ℂ :=
  (f p.1 : ℂ) * ((g p.2 : ℂ) * kernel Δ c ε p.1 p.2)

theorem measurable_probe (Δ c : ℝ) (f g : RealTest) (ε : ℝ) :
    Measurable (probe Δ c f g ε) := by
  have hm : Measurable (fun p : Point 2 × Point 2 => ‖plane (p.1 - p.2)‖) :=
    (radial_continuous.comp (tail_continuous.comp (continuous_fst.sub continuous_snd))).measurable
  unfold probe kernel wave
  fun_prop

theorem bound_probe (hΔ : 0 ≤ Δ) (c : ℝ) (f g : RealTest) (ε : ℝ) :
    ∀ᵐ p, ‖probe Δ c f g ε p‖ ≤ bound Δ c f g p := by
  filter_upwards [away_pair] with p hp
  rw [probe, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (kernel_norm hΔ c ε hp) (abs_nonneg _)) (abs_nonneg _)).trans
    (by unfold bound singular; exact le_of_eq (by ring))

theorem test_integrable (hΔ : 0 ≤ Δ) (hd : Δ < 1) (c : ℝ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Integrable (ordered Δ c f g) := by
  refine ((bound_integrable hΔ hd c hf hg).mono'
    (measurable_probe Δ c f g 0).aestronglyMeasurable (bound_probe hΔ c f g 0)).congr ?_
  filter_upwards [away_pair] with p hp
  rw [probe, ordered, kernel_zero Δ c hp]

theorem test_limit (hΔ : 0 ≤ Δ) (hd : Δ < 1) (c : ℝ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Tendsto (fun ε => ∫ p, probe Δ c f g ε p) (𝓝[>] 0) (𝓝 (∫ p, ordered Δ c f g p)) := by
  refine tendsto_integral_filter_of_dominated_convergence (bound Δ c f g)
    (Eventually.of_forall fun ε => (measurable_probe _ _ _ _ ε).aestronglyMeasurable)
    (Eventually.of_forall (bound_probe hΔ c f g)) (bound_integrable hΔ hd c hf hg) ?_
  filter_upwards [away_pair] with p hp
  rw [ordered, ← kernel_zero Δ c hp]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (kernel_limit Δ c hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
