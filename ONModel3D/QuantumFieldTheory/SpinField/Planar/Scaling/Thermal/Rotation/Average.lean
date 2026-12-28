module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Equal integrated diagonal traces cancel uniformly on small grid
displacements. The comparison uses the averaged plateau itself, whose
lattice integral has a finite limit even in the presence of contact mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

theorem gridAverage_moving {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    {Z : ℕ → Point 2} {z : Point 2} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => gridAverage (R n) f g (Z n)) atTop (𝓝 (averaged f g z)) := by
  have hs : Tendsto (fun n => snap (R n) (Z n)) atTop (𝓝 z) := by
    apply hz.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (show Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) from Spectral.vanishing_spacing hR)
    rw [dist_comm, dist_eq_norm]
    exact snap_near _ _
  obtain ⟨B,hB,hbound⟩ := exists_gridAverage_majorant f g hf hg
  unfold gridAverage averaged
  refine tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun n => ?_) ?_ hB (ae_of_all _ fun x => ?_)
  · exact ((f.continuous.measurable.comp (measurable_snap (R n))).mul
      (g.continuous.measurable.comp ((measurable_snap (R n)).add measurable_const))).aestronglyMeasurable
  · exact (eventually_fine hR).mono fun n hn => ae_of_all _ (hbound (R n) hn (Z n))
  · exact ((f.continuous.tendsto x).comp (tendsto_snap hR x)).mul
      ((g.continuous.tendsto (x+z)).comp ((tendsto_snap hR x).add hs))

theorem gridAverage_plateau_nonneg (R : Scale) (z : Point 2) :
    0 ≤ gridAverage R plateau plateau z :=
  integral_nonneg fun _ => mul_nonneg (plateau_nonneg _) (plateau_nonneg _)

theorem averaged_plateau_pos : 0 < averaged plateau plateau 0 := by
  have hi : Integrable (fun y => plateau y ^ 2) := by
    simp only [sq]
    exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) plateau plateau).integrable
  simp only [averaged, add_zero, ← sq]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (plateau.continuous.pow 2) hi
    (fun _ => sq_nonneg _) (by rw [plateau_one (by simp)]; norm_num)

theorem trace_control {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {f g : RealTest} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (he : averaged f f 0 = averaged g g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ z : Point 2, ‖z‖ < δ →
      |gridAverage (scale (u i)) f f z - gridAverage (scale (u i)) g g z| ≤
        ε * gridAverage (scale (u i)) plateau plateau z := by
  by_contra! h
  choose k hk Z hz hb using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity) n
  have hR := (grows hu).comp (tendsto_atTop_mono hk tendsto_id)
  have hZ : Tendsto Z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hz n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have ht := le_of_tendsto_of_tendsto'
    ((gridAverage_moving hR plateau plateau plateauBump.hasCompactSupport
      plateauBump.hasCompactSupport hZ).const_mul ε)
    (((gridAverage_moving hR f f hf hf hZ).sub (gridAverage_moving hR g g hg hg hZ)).abs)
    (fun n => (hb n).le)
  rw [he, sub_self, abs_zero] at ht
  exact (mul_pos hε averaged_plateau_pos).not_ge ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
