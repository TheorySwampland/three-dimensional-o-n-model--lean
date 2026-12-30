module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! A continuous test of the wall suffices for the full wall norm.
Approximate its sign in the pushforward of the weighted spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Mesh
open Mesh.Height.Variation (copyWall measurable_copyWall)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

variable {ν : Grid.Law} {r : ℕ} {Y X : Observable} {ε C : ℝ}

private theorem clip_dist {x : ℝ} (hx : |x| ≤ 1) (z : ℝ) :
    ‖x - Trim.clip 1 z‖ ≤ ‖x-z‖ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Trim.clip]
  rcases le_total z (-1) with h | h
  · rw [max_eq_left h,min_eq_right (by norm_num),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  rw [max_eq_right h]
  rcases le_total z 1 with h' | h'
  · rw [min_eq_right h']
  rw [min_eq_left h',abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  linarith

theorem wall_dense (hy : Measurable Y) (hi : Integrable Y ν.toMeasure) (hx : WallTest r X)
    (hε : 0 < ε) : ∃ Z, WallTest r Z ∧ Continuous Z ∧
      (∫ σ, |Y σ| * ‖X σ - Z σ‖ ∂ν.toMeasure) ≤ ε := by
  let μ := ν.toMeasure.withDensity (fun σ => ENNReal.ofReal |Y σ|)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.abs.2
  let q := read (N := 2) (cubeWall r)
  have hq : Continuous q := continuous_read _
  let f := X ∘ copyWall r
  have hf : Measurable f := hx.measurable.comp (measurable_copyWall _)
  have hfi : Integrable f (μ.map q) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hx.unit _)
  obtain ⟨g,hg,hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le hε
  let Z := fun σ => Trim.clip 1 (g (q σ))
  have hZ : Continuous Z := continuous_const.min (continuous_const.max (g.continuous.comp hq))
  refine ⟨Z,⟨hZ.measurable,?_,fun _ => Trim.clip_bound zero_le_one _⟩,hZ,?_⟩
  · intro σ τ he
    have h : q σ = q τ := funext fun i => he i.val i.property
    simp only [Z,h]
  have he (σ) : f (q σ) = X σ := by
    refine hx.support fun i h => ?_
    rw [copyWall,fillRegion,dite_eq_left (show i ∈ cubeWall r from h)]
    rfl
  have h₁ : (∫ σ, ‖X σ-Z σ‖ ∂μ) ≤ ε := by
    rw [integral_map (f := fun x => ‖f x - g x‖) hq.measurable.aemeasurable
      (hf.sub g.continuous.measurable).norm.aestronglyMeasurable] at hg
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((hfi.sub hgi).norm.comp_measurable hq.measurable) ?_).trans hg
    exact .of_forall fun σ => by
      simp only [Function.comp_apply,Pi.sub_apply,he]
      exact clip_dist (hx.unit σ) _
  unfold μ at h₁
  rw [integral_withDensity_eq_integral_toReal_smul hy.abs.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h₁
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] using h₁

theorem wallReading_le_of_continuous (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hy : Measurable Y) (hi : Integrable Y ν.toMeasure) (hs : DependsOn Y (box r : Set Site))
    (h : ∀ Z, WallTest r Z → Continuous Z → |∫ σ, Y σ * Z σ ∂ν.toMeasure| ≤ C) :
    wallReading ν Y r ≤ C := by
  obtain ⟨X,hx,hread⟩ := (preservesWall_state hν r).test hr hy hi hs
  rw [hread]
  have hint {d : Observable} (hd : WallTest r d) :
      Integrable (fun σ => Y σ * d σ) ν.toMeasure :=
    hi.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Z,hz,hc,he⟩ := wall_dense hy hi hx hε
  have h₁ : (∫ σ, Y σ * X σ ∂ν.toMeasure) - ∫ σ, Y σ * Z σ ∂ν.toMeasure ≤ ε := by
    rw [← integral_sub (hint hx) (hint hz)]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    simpa only [← mul_sub,abs_mul,Real.norm_eq_abs] using he
  linarith only [h₁,(le_abs_self _).trans (h Z hz hc)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
