module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The difference between a smooth cutoff and a sharp spherical hole is bounded and supported on a compact annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

def hole (δ : ℝ) (z : Vector) : ℝ := if radius z ≤ δ then 1 else 0

def mask (ε δ : ℝ) (z : Vector) : ℝ :=
  radialCut (ε⁻¹ • z) - hole δ z

theorem measurable_mask (ε δ : ℝ) : Measurable (mask ε δ) := by
  have hc : Continuous (fun z : Vector => radius z) := by unfold radius; fun_prop
  have ht : Measurable (fun x : Vector => radialCut (ε⁻¹ • x)) :=
    radialCut_cutoff.smooth.continuous.measurable.comp (show Measurable (fun z : Vector => ε⁻¹ • z) by fun_prop)
  have hh : Measurable (hole δ) := Measurable.ite (measurableSet_le hc.measurable
    measurable_const) measurable_const measurable_const
  exact ht.sub hh

theorem mask_bound (ε δ : ℝ) (z : Vector) : ‖mask ε δ z‖ ≤ 2 := by
  have hh : ‖hole δ z‖ ≤ 1 := by unfold hole; split <;> simp
  exact (norm_sub_le _ _).trans (by
    rw [Real.norm_eq_abs (radialCut _)]
    simpa only [one_add_one_eq_two] using add_le_add (radialCut_bound (ε⁻¹ • z)) hh)

theorem mask_small (hε : 0 < ε) {z : Vector} (hz : ‖z‖ ≤ min ε (δ/2)) :
    mask ε δ z = 0 := by
  rw [mask,hole,ite_eq_left (show radius z ≤ δ by linarith only [radius_le_norm z,(le_min_iff.mp hz).2]),
    radialCut_cutoff.one _ (by
      rw [norm_smul_of_nonneg (inv_pos.mpr hε).le,inv_mul_le_iff₀ hε,mul_one]
      exact (le_min_iff.mp hz).1),sub_self]

theorem mask_large (hε : 0 < ε) {z : Vector} (hz : max (2*ε) δ < ‖z‖) :
    mask ε δ z = 0 := by
  have hh := max_lt_iff.mp hz
  rw [mask,hole,ite_eq_right (hh.2.trans_le (norm_le_radius z)).not_ge,
    radialCut_cutoff.zero _ (by
      rw [norm_smul_of_nonneg (inv_pos.mpr hε).le,lt_inv_mul_iff₀ hε,mul_comm]
      exact hh.1),sub_zero]

def adjust (ε δ : ℝ) (F : Vector → E) (z : Vector) := mask ε δ z • F z

def difference (ε δ : ℝ) (F : Vector → E) := ∫ z, adjust ε δ F z

variable {F : Vector → E} {R : ℝ}

theorem adjust_bound (F : Vector → E) (ε δ : ℝ) (z : Vector) :
    ‖adjust ε δ F z‖ ≤ 2 * ‖F z‖ := by
  rw [adjust,norm_smul]
  exact mul_le_mul_of_nonneg_right (mask_bound _ _ _) (norm_nonneg _)

theorem adjust_integrable (hf : Integrable F) (ε δ : ℝ) : Integrable (adjust ε δ F) :=
  (hf.norm.const_mul 2).mono'
    ((measurable_mask ε δ).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall (adjust_bound F ε δ))

theorem adjust_local (hε : 0 < ε) (hδ : 0 < δ) (hb : max (2*ε) δ < R)
    (hf : ContinuousOn F (puncture R)) : Integrable (adjust ε δ F) := by
  let K := Metric.closedBall (0:Vector) (max (2*ε) δ) ∩ {z | min ε (δ/2) ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hs : K ⊆ puncture R := by
    intro z hz
    exact ⟨(lt_min hε (half_pos hδ)).trans_le hz.2,
      lt_of_le_of_lt (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1) hb⟩
  have hi := (hf.mono hs).integrableOn_compact hK (μ := volume)
  have he : adjust ε δ F = adjust ε δ (K.indicator F) := by
    funext z
    by_cases h : z ∈ K
    · rw [adjust,adjust,Set.indicator_of_mem h]
    rw [adjust,adjust,Set.indicator_of_notMem h,smul_zero]
    have hz : mask ε δ z = 0 := by
      by_cases h₁ : ‖z‖ ≤ min ε (δ/2)
      · exact mask_small hε h₁
      exact mask_large hε (lt_of_not_ge fun h₂ =>
        h ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using h₂,le_of_not_ge h₁⟩)
    rw [hz,zero_smul]
  rw [he]
  exact adjust_integrable (hi.integrable_indicator hK.measurableSet) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
