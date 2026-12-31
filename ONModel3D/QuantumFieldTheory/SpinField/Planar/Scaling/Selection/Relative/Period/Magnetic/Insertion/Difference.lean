module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For each matched leg, any two shrinking cutoffs agree in the limit after subtraction of an integrable common principal part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

variable {F : Vector → E} {R : ℝ} {a b : ℝ → ℝ}

structure Shrinks (a : ℝ → ℝ) : Prop where
  tendsto : Tendsto a (𝓝[>] 0) (𝓝 0)
  pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a t

theorem Shrinks.small (ha : Shrinks a) (hb : Shrinks b) (h : 0 < R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), max (2*a t) (b t) < R := by
  have ht := (ha.tendsto.const_mul 2).max hb.tendsto
  rw [mul_zero,max_self] at ht
  exact ht.eventually (gt_mem_nhds h)

theorem difference_global [CompleteSpace E] (ha : Shrinks a) (hb : Shrinks b) (hf : Integrable F) :
    Tendsto (fun t => difference (a t) (b t) F) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t => ∫ z, adjust (a t) (b t) F z) (𝓝[>] 0)
      (𝓝 (∫ _ : Vector, (0:E))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 2 * ‖F z‖)
      (Eventually.of_forall fun t => (adjust_integrable hf (a t) (b t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall (adjust_bound F (a t) (b t)))
      (hf.norm.const_mul 2) (Eventually.of_forall fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hz : z = 0
    · filter_upwards [ha.pos,hb.pos] with t ht hu
      rw [adjust,mask_small ht (by rw [hz,norm_zero]; exact (lt_min ht (half_pos hu)).le),zero_smul]
    filter_upwards [ha.pos,ha.small hb (norm_pos_iff.mpr hz)] with t ht hu
    rw [adjust,mask_large ht hu,zero_smul]
  rw [integral_zero] at ht
  exact ht

theorem difference_local [CompleteSpace E] (ha : Shrinks a) (hb : Shrinks b)
    (h : 0 < R) (hf : IntegrableOn F (puncture R)) :
    Tendsto (fun t => difference (a t) (b t) F) (𝓝[>] 0) (𝓝 0) := by
  refine (difference_global ha hb (hf.integrable_indicator (puncture_measurable _))).congr' ?_
  filter_upwards [ha.pos,hb.pos,ha.small hb h] with t ht hu hv
  unfold difference
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ puncture R
  · rw [adjust,adjust,Set.indicator_of_mem hz]
  have hm : mask (a t) (b t) z = 0 := by
    by_cases he : z = 0
    · exact mask_small ht (by rw [he,norm_zero]; exact (lt_min ht (half_pos hu)).le)
    exact mask_large ht (hv.trans_le (le_of_not_gt (fun h₁ => hz ⟨norm_pos_iff.mpr he,h₁⟩)))
  rw [adjust,adjust,hm,zero_smul,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
