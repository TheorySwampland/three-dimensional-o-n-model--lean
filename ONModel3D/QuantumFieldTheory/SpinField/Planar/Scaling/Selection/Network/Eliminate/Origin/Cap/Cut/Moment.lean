module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One shrinking coordinate strip forces a compact mixed moment to
vanish, even when the other compact tests overlap or repeat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Interaction (Kernel)
open scoped Topology

theorem mixed_moment_zero {μ : FieldLaw 2} {K : Kernel 2}
    (hμ : RepresentsCompactMoments μ K) {k : ℕ} (l : Fin k → Fin 2)
    {g : Fin k → RealTest} (hg : ∀ j, HasCompactSupport ⇑(g j))
    (F : ℕ → Fin k → RealTest) (hF : ∀ n j, HasCompactSupport ⇑(F n j))
    (hb : ∀ n j x, |F n j x| ≤ |g j x|)
    (j₀ : Fin k) (hz : ∀ x : Point 2, x 0 ≠ 0 → ∀ᶠ n in atTop, F n j₀ x = 0) :
    Tendsto (fun n => mixedMoment μ (fun j => componentTest (l j) (F n j))) atTop (𝓝 0) := by
  have hi := hμ k l g hg
  have hFi (n : ℕ) := hμ k l (F n) (hF n)
  simp_rw [fun n => (hFi n).2]
  have hae : ∀ᵐ x : Config 2 k, x j₀ 0 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => (volume : Measure (Point 2))) j₀).ae
      (Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0)
  have ht : ∀ᵐ x : Config 2 k,
      Tendsto (fun n => K k l x * ∏ j, F n j (x j)) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz (x j₀) hx] with n hn
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hn, mul_zero]
  simpa only [integral_zero] using (tendsto_integral_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun x => ‖K k l x * ∏ j, g j (x j)‖)
    (fun n => (hFi n).1.aestronglyMeasurable) hi.1.norm
    (fun n => Eventually.of_forall fun x => by
      simp only [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hb n j _)) (abs_nonneg _))
    ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
