module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Cut.Strip
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Shrinking the strip about the time plane leaves an integrable
majorant. Away from that null plane the remainder is eventually zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

theorem cut (x : Point 2) {g : RealTest} (hg : Window g) :
    ∃ u v s : ℕ → RealTest, (∀ n, Above x 0 (u n)) ∧ (∀ n, Below x 0 (v n)) ∧
      (∀ n, Window (s n)) ∧ (∀ n y, s n y ≤ g y) ∧ (∀ n, g = u n + v n + s n) ∧
      Tendsto (fun n => ∫ y, s n y) atTop (𝓝 0) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u v s hu hv hs hg' he hz using fun n =>
    cut_at x 0 hg (show 0 < r n by unfold r; positivity)
  refine ⟨u,v,s,hu,hv,hs,hg',he,?_⟩
  have hplane : ∀ᵐ y : Point 2, y 0 ≠ x 0 :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 (x 0)
  have ht : ∀ᵐ y : Point 2, Tendsto (fun n => s n y) atTop (𝓝 0) := by
    filter_upwards [hplane] with y hy
    have hd := abs_pos.mpr (sub_ne_zero.mpr hy)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_le_const (half_pos hd)] with n hn
    exact (hz n y (by linarith only [hn])).symm
  have hb (n : ℕ) : ∀ᵐ y : Point 2, ‖s n y‖ ≤ g y := by
    filter_upwards with y
    rw [Real.norm_of_nonneg ((hs n).2 y)]
    exact hg' n y
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n y => s n y) (f := fun _ => (0 : ℝ)) (⇑g)
    (fun n => (s n).integrable.aestronglyMeasurable) g.integrable hb ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
