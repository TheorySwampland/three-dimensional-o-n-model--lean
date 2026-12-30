module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mean of a nonnegative reading of a box inside a large free cube is
bounded by its prediction on the wall of the box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian ProbabilityTheory
open Stress.Fixed (IsBoundedObservable exterior gibbsAverage prediction)
open Stress.Fixed.Construction (freeCube Apart prediction_eq_integral wall_dependsOn)

private theorem inside {R n : ℕ} (hR : 2*n ≤ R) (hn : 0 < n) {a : Site} (ha : a ∈ box R) :
    neighborhood (move a (box (n-1))) ⊆ box (4*R) := by
  refine (XY.Current.Packing.neighborhood_move_subset a _).trans fun x hx => ?_
  have h₁ : x - a ∈ neighborhood (box (n-1)) := by
    rw [← add_sub_cancel a x,mem_move] at hx
    exact hx
  have h₂ := (Pressure.box_mem_iff _ _).mp (Critical.Activation.neighborhood_box _ h₁)
  have h₃ := (Pressure.box_mem_iff _ _).mp ha
  refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
  have h₄ := h₂ j
  have h₅ := h₃ j
  rw [Pi.sub_apply] at h₄
  push_cast at h₄ ⊢
  omega

private theorem preserved {R : ℕ} {Λ : Finset Site} (h : neighborhood Λ ⊆ box (4*R)) :
    specification 2 betaChi Λ ∘ₘ (freeCube R).toMeasure = (freeCube R).toMeasure := by
  let μ : ProbabilityMeasure (SpinConfiguration 2) := ⟨specification 2 betaChi Λ ∘ₘ (freeCube R).toMeasure,inferInstance⟩
  suffices μ = freeCube R from congrArg ProbabilityMeasure.toMeasure this
  apply ext_of_observe
  intro S F
  have hi : Integrable (observe F) (specification 2 betaChi Λ ∘ₘ (freeCube R).toMeasure) :=
    (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_specification _ _ _ hi).trans ?_
  simp only [integral_updateLaw]
  exact (integral_resample_of_interior betaChi h 0 (exterior 0) (observe F)).symm

theorem wall_cube : ∃ C : ℝ, 0 < C ∧ ∀ (R n : ℕ), 2 ≤ n → 2*n ≤ R → ∀ a ∈ box R, ∀ Y : SpinConfiguration 2 → ℝ, Local n Y →
    (∫ σ, Y (StatisticalMechanics.shift a σ) ∂(freeCube R).toMeasure) ≤ C * prediction Y n := by
  obtain ⟨C,hC,h⟩ := product_cube
  refine ⟨C,hC,fun R n hn hR a ha Y hY => ?_⟩
  let Λ := move a (box (n-1))
  let X : SpinConfiguration 2 → ℝ := fun σ => Y (StatisticalMechanics.shift a σ)
  let p := gibbsAverage (box (n-1)) Y
  obtain ⟨B,hB⟩ := hY.bounded.2
  have hX : Measurable X := hY.bounded.1.comp (continuous_shift _).measurable
  have hs := preserved (R := R) (inside hR (by omega) ha)
  have hi : Integrable X (specification 2 betaChi Λ ∘ₘ (freeCube R).toMeasure) :=
    Integrable.of_bound hX.aestronglyMeasurable B (.of_forall fun σ => hB _)
  have h₁ := integral_specification betaChi Λ (freeCube R) hi
  rw [hs] at h₁
  have h₂ (σ : SpinConfiguration 2) : (∫ τ, X τ ∂(updateLaw betaChi Λ σ).toMeasure) = p (StatisticalMechanics.shift a σ) :=
    Scaling.Thermal.Heated.Insertion.average_translate (b := betaChi) hY.bounded.1 a (box (n-1)) σ
  have hp : Local n p := ⟨hY.bounded.gibbsAverage _,
    (wall_dependsOn (by omega) hY.bounded.1 hY.reads).mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩
  have h₃ := h R 1 n hn hR (fun _ => a) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => ha) (fun _ => p) (fun _ => hp)
  simp only [Fin.prod_univ_one,pow_one] at h₃
  rw [prediction_eq_integral hY.bounded.1]
  refine le_trans ?_ h₃
  refine h₁.trans_le ((le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_))
  exact integral_congr_ae (.of_forall fun σ => congrArg abs (h₂ σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
