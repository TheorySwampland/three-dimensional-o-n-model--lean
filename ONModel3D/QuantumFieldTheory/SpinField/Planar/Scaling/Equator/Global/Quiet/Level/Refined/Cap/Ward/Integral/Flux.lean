module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Integral.Line
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Integrate one derivative in the disk along its horizontal or
vertical chords. The holomorphic structure is irrelevant here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral

open MeasureTheory Metric Real Set
open scoped Topology

variable {D : ℝ} {F G : ℂ → ℝ}

def Slope (D : ℝ) (F G : ℂ → ℝ) (e : ℂ) : Prop :=
  ∀ z ∈ ball (0:ℂ) D, HasDerivAt (fun t : ℝ => F (z + t • e)) (G z) 0

private theorem on_line {e : ℂ} (h : Slope D F G e)
    {z : ℝ → ℂ} (hz : ∀ t s : ℝ, z (t+s) = z t + s • e)
    (t : ℝ) (ht : z t ∈ ball 0 D) : HasDerivAt (F ∘ z) (G (z t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_apply,zero_add,hz,zero_smul,add_zero] using
    (h _ ht).tendsto_slope_zero

def xy (x y : ℝ) : ℂ := (x:ℂ) + y*Complex.I

theorem xy_eq (p : ℝ × ℝ) : Complex.measurableEquivRealProd.symm p = xy p.1 p.2 := by
  apply Complex.ext <;> simp [xy]

theorem xy_norm (x y : ℝ) : ‖xy x y‖^2 = x^2+y^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [xy,sq]

private theorem rectangle (hG : ContinuousOn G (closedBall 0 D)) :
    Integrable (fun p : ℝ × ℝ => (ball 0 D).indicator G (xy p.1 p.2)) (volume.prod volume) ∧
    (∫ z in ball 0 D, G z) = ∫ p : ℝ × ℝ, (ball 0 D).indicator G (xy p.1 p.2)
        ∂(volume.prod volume) := by
  have hi : Integrable ((ball 0 D).indicator G) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hG.integrableOn_compact (isCompact_closedBall 0 D)).mono_set ball_subset_closedBall)
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  have he := hm.integrable_comp_of_integrable hi
  rw [← integral_indicator measurableSet_ball,
    ← hm.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp only [Function.comp_def,xy_eq,Measure.volume_eq_prod] at he ⊢
  exact ⟨he,trivial⟩

theorem horizontal (hD : 0 < D)
    (hF : ContinuousOn F (closedBall 0 D)) (hG : ContinuousOn G (closedBall 0 D))
    (h₀ : ∀ z : ℂ, ‖z‖ = D → F z = 0) (hd : Slope D F G 1) :
    (∫ z in ball 0 D, G z) = 0 := by
  obtain ⟨hi,he⟩ := rectangle hG
  rw [he,integral_prod_symm _ hi]
  have hz (y : ℝ) : (∫ x, (ball 0 D).indicator G (xy x y)) = 0 := by
    refine line hD (fun x => xy x y) (by unfold xy; fun_prop) y
      (fun t => xy_norm t y) hF hG h₀ (on_line hd ?_)
    intro t s
    apply Complex.ext <;> simp [xy]
  simp only [hz,integral_zero]

theorem vertical (hD : 0 < D)
    (hF : ContinuousOn F (closedBall 0 D)) (hG : ContinuousOn G (closedBall 0 D))
    (h₀ : ∀ z : ℂ, ‖z‖ = D → F z = 0) (hd : Slope D F G Complex.I) :
    (∫ z in ball 0 D, G z) = 0 := by
  obtain ⟨hi,he⟩ := rectangle hG
  rw [he,integral_prod _ hi]
  have hz (x : ℝ) : (∫ y, (ball 0 D).indicator G (xy x y)) = 0 := by
    refine line hD (xy x) (by unfold xy; fun_prop) x
      (fun t => (xy_norm x t).trans (add_comm _ _)) hF hG h₀ (on_line hd ?_)
    intro t s
    apply Complex.ext <;> simp [xy]
  simp only [hz,integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral
end
