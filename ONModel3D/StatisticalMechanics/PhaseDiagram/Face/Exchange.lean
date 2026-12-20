module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Mean
import Mathlib.Analysis.Normed.Module.Normalize

/-! Exchange of two transverse axes on a supporting face,
continuity/resample.md, lines 92–96. A single reflection in the
coordinate difference suffices for the one-site mean comparison
in Critical.Amplitude.Recovery.Mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (pr measurable_pr)
open Amplitude (axis axis_orthogonal height_axis square continuous_square
  length continuous_length sum_square Saturated continuous_prediction continuous_atSite)

variable {N : ℕ+} {β : ℝ} {e i j : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem transverse_exchange (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e) :
    ∃ u : Spin N, u.val e = 0 ∧ ∀ s : Spin N,
      (rotateSpin (Sign.mirror u) s).val i = s.val j := by
  let v := (axis j).val - (axis i).val
  have hv : v ≠ 0 := by
    intro hz
    have h := axis_orthogonal hij.symm
    rw [sub_eq_zero.mp hz,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow] at h
    exact one_ne_zero h
  let u : Spin N := ⟨NormedSpace.normalize v,by
    rw [Metric.mem_sphere,dist_zero_right,NormedSpace.norm_normalize_eq_one_iff]
    exact hv⟩
  have hs : ℝ ∙ u.val = ℝ ∙ v := Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
  have he : Sign.mirror u (axis j).val = (axis i).val := by
    refine (congrArg (fun K : Submodule ℝ (SpinSpace N) => Kᗮ.reflection (axis j).val)
      hs).trans ?_
    exact Submodule.reflection_sub ((norm_eq_of_mem_sphere (axis j)).trans
      (norm_eq_of_mem_sphere (axis i)).symm)
  refine ⟨u,?_,fun s => ?_⟩
  · rw [← height_axis e u]
    change ⟪(axis e).val,NormedSpace.normalize v⟫_ℝ = 0
    rw [NormedSpace.normalize,real_inner_smul_right]
    simp only [v,inner_sub_right,axis_orthogonal hje.symm,axis_orthogonal hie.symm,
      sub_self,mul_zero]
  · rw [← height_axis i,← height_axis j]
    change ⟪(axis i).val,Sign.mirror u s.val⟫_ℝ = ⟪(axis j).val,s.val⟫_ℝ
    rw [← he,(Sign.mirror u).inner_map_map]

theorem square_integral_swap (hβ : 0 < β) (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (hμ : Dominated β e μ) (x : Site) :
    (∫ τ, (square i τ x).val ∂μ.toMeasure) = ∫ τ, (square j τ x).val ∂μ.toMeasure := by
  obtain ⟨u,hu,hs⟩ := transverse_exchange hij hie hje
  have hc : Continuous fun τ => (square i τ x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp (continuous_square i))
  have he := congrArg (fun ρ : ProbabilityMeasure (SpinConfiguration N) =>
    ∫ τ, (square i τ x).val ∂ρ.toMeasure) (hμ.reflection hβ u hu)
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig _).measurable.aemeasurable hc.aestronglyMeasurable] at he
  refine he.symm.trans (integral_congr_ae (Eventually.of_forall fun τ => ?_))
  exact congrArg (fun a : ℝ => a^2) (hs (τ x))

theorem twice_square_integral (hβ : 0 < β) (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (hμ : Dominated β e μ) (x : Site) :
    2 * (∫ τ, (square i τ x).val ∂μ.toMeasure) =
      ∫ U, length U x ^ 2 ∂μ.toMeasure.map (pr i j) := by
  have hl : Continuous fun U : Activation.Record i j => length U x ^ 2 :=
    ((continuous_apply x).comp (continuous_length i j)).pow 2
  have hc (a : Fin N) : Continuous fun τ => (square a τ x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp (continuous_square a))
  rw [two_mul]
  nth_rw 2 [square_integral_swap hβ hij hie hje hμ x]
  rw [← integral_add ((hc i).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc j).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_map (measurable_pr i j).aemeasurable hl.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun τ => sum_square hij τ x)

theorem square_integral_eq (hβ : 0 < β) (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (hμ : Dominated β e μ) (hν : Dominated β e ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) (x : Site) :
    (∫ τ, (square i τ x).val ∂μ.toMeasure) = ∫ τ, (square i τ x).val ∂ν.toMeasure := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [twice_square_integral hβ hij hie hje hμ x,twice_square_integral hβ hij hie hje hν x,hp]

theorem transfer_saturated (hs : Saturated i j β μ) (hβ : 0 < β)
    (hij : i ≠ j) (hie : i ≠ e) (hje : j ≠ e)
    (hμ : Dominated β e μ) (hν : Dominated β e ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) :
    Saturated i j β ν := by
  intro x
  rw [← square_integral_eq hβ hij hie hje hμ hν hp x]
  apply (hs x).congr'
  filter_upwards with D
  have hc := continuous_prediction i j β (continuous_atSite D x)
  rw [← integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable,hp,
    integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
