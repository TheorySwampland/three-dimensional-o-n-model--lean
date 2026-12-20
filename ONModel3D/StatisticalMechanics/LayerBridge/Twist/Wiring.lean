module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Average over the common angles before passing to infinite coupling,
os/vector/bridge.md, lines 54–59, and ising-ii/prism/joint.md, lines 79–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory PhaseDiagram
open scoped Topology

variable {I K : Type} [Fintype I] [Fintype K] {F W : (I → Circle) → ℝ}

def attached (T : Finset I) (r : I → K) (t : ℝ) (F : (I → Circle) → ℝ) : ℝ :=
  ∫ a, (∫ z, F z * star T r t a z ∂XY.product I) ∂XY.product K

omit [Fintype K] in
private theorem norm_star_average_le (T : Finset I) (r : I → K) (t : ℝ) (a : K → Circle)
    (f : C(I → Circle, ℝ)) :
    ‖(∫ z, f z * star T r t a z ∂XY.product I) / scale T t‖ ≤ ‖f‖ := by
  have hs : Continuous (star T r t a) := continuous_curry a (continuous_star T r t)
  rw [norm_div, Real.norm_eq_abs (scale T t), abs_of_pos (scale_pos T t),
    div_le_iff₀ (scale_pos T t)]
  have hi : Integrable (fun z => ‖f‖ * star T r t a z) (XY.product I) :=
    (hs.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs (star T r t a z), abs_of_pos (star_pos T r t a z)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (star_pos T r t a z).le
  · rw [integral_const_mul, integral_star]

variable [DecidableEq I]

theorem tendsto_attached (T : Finset I) (r : I → K) (hF : Continuous F) :
    Tendsto (fun t : ℝ => attached T r t F / scale T t) atTop
      (𝓝 (∫ a, pinned T F (a ∘ r) ∂XY.product K)) := by
  let f : C(I → Circle, ℝ) := ⟨F, hF⟩
  have hc (t : ℝ) : Continuous (fun a => ∫ z, F z * star T r t a z ∂XY.product I) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := fun a z => F z * star T r t a z) isCompact_univ
      ((hF.comp continuous_snd).mul (continuous_star T r t)).continuousOn
      (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  simp only [attached, ← integral_div (μ := XY.product K)]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun t => ((hc t).div_const (scale T t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun a => norm_star_average_le T r t a f)
    (integrable_const _) (ae_of_all _ fun a => tendsto_star T r a hF)

theorem tendsto_wiredMass {S T : Finset I} (_hd : Disjoint S T) (r : I → K)
    (hW : Continuous W) (v : I → Circle) :
    Tendsto (fun t : ℝ => attached T r t (fun z => W (fixAngles S v z)) / scale T t)
      atTop (𝓝 (wiredMass S T W r v)) := by
  have hc : Continuous (fun z => W (fixAngles S v z)) :=
    continuous_curry v (hW.comp (continuous_fixAngles S))
  simpa only [pinned, wiredMass, joint, fixAngles_union] using tendsto_attached T r hc

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
