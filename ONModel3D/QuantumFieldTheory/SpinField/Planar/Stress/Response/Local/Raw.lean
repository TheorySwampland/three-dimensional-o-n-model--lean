module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Three

/-! The unprojected three-box estimate. The local observable at the root
may have either parity under spatial inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable}

theorem orientation_id (X : Observable) : orientation X 2 = X := by
  funext σ
  apply congrArg X
  funext y
  simp only [Function.comp_apply]
  apply congrArg σ
  funext i
  simp [QFTInfra.Lattice.MaximalCorrelation.signedPermutation, facePermutation, direction]

theorem integrable_word (hν : IsFreeBoundaryState betaChi ν) (hi : Integrable X ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (l : Colors) (x : Sites) :
    Integrable (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) *
      spinWord z b l (Fin.tail x) σ) ν.toMeasure := by
  simpa only [orientation_id] using orientation_integrable hν hi x 2 z b l

theorem tendsto_cut (hν : IsFreeBoundaryState betaChi ν) (hm : Measurable X)
    (hi : Integrable X ν.toMeasure) (z : Spacing → Spacing) (b : Spacing)
    (l : Colors) (x : Sites) :
    Tendsto (fun j => wordAt ν z b l (orbitCut X j) x) atTop (𝓝 (wordAt ν z b l X x)) := by
  let P (σ : SpinConfiguration 2) := QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ
  let Y := spinWord z b l (Fin.tail x)
  refine tendsto_integral_of_dominated_convergence
    (fun σ => |X (P σ) * Y σ|) ?_ (integrable_word hν hi z b l x).abs ?_ ?_
  · exact fun j => (integrable_word hν ((orbitCut_bounded hm j).integrable ν)
      z b l x).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (orbitCut_bound _ _ _).1 (abs_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X (P σ)] with j hj
    exact congrArg (· * Y σ) hj.symm

theorem three_box (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hp : SpinPrediction z) (L : Set (Config 2 3)) (hL : IsCompact L)
    (hi : ∀ y ∈ L, Function.Injective y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Sites, position (mesh n) ∘ x ∈ L →
      ∀ X : Observable, Measurable X → Integrable X ν.toMeasure →
        DependsOn X (box ⌊ρ * n⌋₊ : Set Site) → ∀ l : Colors,
          |wordAt ν z (mesh n) l X x| ≤ C * prediction X ⌊ρ * n⌋₊ := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_apart_radius hL hi
  obtain ⟨C, hC, hc⟩ := hw 3
  have ht : Tendsto (fun n : ℕ => (mesh n).val * (⌊ρ * n⌋₊ : ℝ)) atTop (𝓝 ρ) := by
    refine ((tendsto_nat_floor_mul_div_atTop hρ.le).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mesh_val hn, ← div_eq_inv_mul]
    rfl
  obtain ⟨U, hU, hu⟩ := hp mesh (fun n => ⌊ρ * n⌋₊) ρ mesh_vanishing hρ ht
  have ht' := tendsto_nat_floor_mul_atTop ρ hρ
  refine ⟨ρ, hρ, C * U ^ 2, by positivity, ?_⟩
  filter_upwards [hu, ht'.eventually hc, ht'.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hw' hr hn' x hx X hm hX hs l
  have hx' := hsep (mesh n) x hx
  rw [mesh_val hn', inv_inv] at hx'
  refine le_of_tendsto_of_tendsto (tendsto_cut hν hm hX z (mesh n) l x).abs
    ((Shell.tendsto_prediction_cut hν hm hX hs hr le_rfl).const_mul _)
    (Eventually.of_forall fun j => ?_)
  simpa only [orientation_id] using bounded_pair hν hr hx' (hw' x hx') hC hn
    (orbitCut_bounded hm j) (orbitCut_dependsOn hs j) 2 l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
