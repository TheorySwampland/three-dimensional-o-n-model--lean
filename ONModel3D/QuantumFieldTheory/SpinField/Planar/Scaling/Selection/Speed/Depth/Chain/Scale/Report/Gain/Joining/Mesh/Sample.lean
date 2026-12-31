module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuous tests see the probe in each cell as its mass at the
cell center, with one common modulus on the whole finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical StatisticalMechanics Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open Recovery.Letter.Bump (mesh)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Division (center)
open scoped Classical Topology

variable {ψ f : RealTest} {Q : FieldLaw 2} {M n : ℕ} {i : Site} {g : Point 2 → ℝ}

def volumeAt (n : ℕ) := ((width n:ℝ)⁻¹)^3

theorem cell_compact (hψ : Probe Q ψ) (n : ℕ) (i : Site) :
    HasCompactSupport ⇑(cell ψ n i) :=
  .of_support_subset_isCompact (isCompact_closedBall (center n i) ((width n:ℝ)⁻¹))
    fun _ hx => Metric.mem_closedBall.mpr (cell_near hψ hx).le

theorem cell_mul (hψ : Probe Q ψ) (hg : Continuous g) (n : ℕ) (i : Site) :
    Integrable (fun x => cell ψ n i x * g x) := by
  refine ((cell ψ n i).continuous.mul hg).integrable_of_hasCompactSupport ?_
  exact (cell_compact hψ n i).mul_right

theorem sample (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ))
    (hg : Continuous g) (hs : HasCompactSupport g) (h : ∀ x, f x = 0 → g x = 0) :
    Tendsto (fun n => ∑ i ∈ sites M n f, volumeAt n * g (center n i)) atTop (𝓝 (∫ x, g x)) := by
  have ha : Vanishing Recovery.Letter.Bump.mesh := tendsto_inv_atTop_zero.comp mesh_limit
  refine (Recovery.Block.Union.Boundary.Integral.riemann ha hg hs).congr' (.of_forall fun n => ?_)
  change (∑' i, volumeAt n * g (center n i)) = _
  refine tsum_eq_sum (fun i hi => ?_)
  rw [h _ (outside hf hi),mul_zero]

theorem variation (hψ : Probe Q ψ) (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ))
    (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ sites M n f,
      |(∫ x, cell ψ n i x * g x) - volumeAt n * mass ψ * g (center n i)| ≤
        volumeAt n * mass ψ * ε := by
  have hc := (isCompact_closedBall (0:Point 2) (M+1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  have ht : Tendsto (fun n => (width n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp mesh_limit
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn i hi
  have ha : ‖center n i‖ ≤ (M:ℝ) := hf _ (selected hi)
  have hb (x : Point 2) (hx : cell ψ n i x ≠ 0) : |g x - g (center n i)| ≤ ε := by
    have h₀ := cell_near hψ hx
    have h₁ := dist_triangle x (center n i) 0
    rw [dist_zero_right,dist_zero_right] at h₁
    have h₂ := h₀.trans_le (inv_le_one_of_one_le₀
      (by exact_mod_cast (show 1 ≤ width n from width_pos _)))
    rw [← Real.dist_eq]
    exact (hu x (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [ha,h₁,h₂]))
      (center n i) (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [ha])) (h₀.trans hn)).le
  have hi' : Integrable (cell ψ n i) := (cell ψ n i).integrable
  rw [volumeAt,← cell_integral ψ n i,← integral_mul_const,← integral_mul_const,
    ← integral_sub (cell_mul hψ hg _ _) (hi'.mul_const _)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((cell_mul hψ hg _ _).sub (hi'.mul_const _)).abs (hi'.mul_const _) (fun x => ?_))
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ cell ψ n i x from hψ.nonneg _)]
  by_cases hx : cell ψ n i x = 0
  · rw [hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hb x hx) (hψ.nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
