module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! The score of a trimmed table on a wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

open StatisticalMechanics
open Filter
open scoped ProbabilityTheory

variable {I : Type} [Fintype I] {Λ : Finset Site} {ν : Law}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)
local notation "Sample" => (SpinConfiguration 2 × Noise)

variable (β) in
/-- Retain the true noisy observation when the prior is changed to
the conditional law given the external configuration. -/
def wallSample (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) (p : Sample) : ℝ :=
  sampledScore (updateLaw β Λ p.1) S V i b p

variable (β) in
def wallLaw (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) (p : Sample) : Measure ℝ :=
  scoreLaw (updateLaw β Λ p.1) S V i b p

theorem wallLaw_measurable (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Measurable (wallLaw β Λ S V i b) := by
  let κ : Kernel Sample (SpinConfiguration 2) :=
    (specification 2 β Λ).comap Prod.fst measurable_fst
  have hκ (p : Sample) : κ p = (updateLaw β Λ p.1).toMeasure := rfl
  have hh := measurable_scoreLaw (P := fun p : Sample => updateLaw β Λ p.1)
    κ hκ hS hV i b (q := id) measurable_id
  exact hh

theorem wallSample_measurable (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Measurable (wallSample β Λ S V i b) := by
  let κ : Kernel Sample ℝ := ⟨wallLaw β Λ S V i b, wallLaw_measurable Λ hS hV i b⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun p => scoreLaw_probability (updateLaw β Λ p.1) hS hV i b p⟩
  have hm := (measurable_id (α := ℝ)).stronglyMeasurable.integral_kernel (κ := κ)
  have he : wallSample β Λ S V i b = fun p => ∫ t, id t ∂κ p := by
    funext p
    change sampledScore (updateLaw β Λ p.1) S V i b p =
      ∫ t, id t ∂scoreLaw (updateLaw β Λ p.1) S V i b p
    dsimp only [sampledScore, scoreLaw, image]
    rw [integral_map (measurable_score hS hV _ _ _).aemeasurable
      measurable_id.aestronglyMeasurable, posterior_eq_integral _ hS]
    rfl
  rw [he]
  exact hm.measurable

private theorem wall_control_at (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (σ : SpinConfiguration 2) :
    let μ := updateLaw β Λ σ
    ClipControl (μ.toMeasure.prod (noise I)) (wallSample β Λ S V i b)
      (wallLaw β Λ S V i b) (speedSq μ V i b) := by
  intro μ
  have hm := fun u => (hS u).1
  have hn := fun k a j => (hV k a j).1
  have he : ∀ᵐ p : Sample ∂μ.toMeasure.prod (noise I), updateLaw β Λ p.1 = μ :=
    (Measure.quasiMeasurePreserving_fst (ν := noise I)).ae (update_stable_ae Λ σ)
  refine (bounded_score_control μ hS hV i b).congr
    (wallSample_measurable Λ hm hn i b) (wallLaw_measurable Λ hm hn i b)
    (fun p => scoreLaw_probability (updateLaw β Λ p.1) hm hn i b p) ?_ ?_
  · filter_upwards [he] with p hp
    rw [wallSample, hp]
  · filter_upwards [he] with p hp
    rw [wallLaw, hp]

omit [Fintype I] in
private theorem speedSq_average (hν : Row β ν) (Λ : Finset Site)
    (hV : ∀ k a j, IsBoundedObservable (V k a j)) (i : I) (b : Axis) :
    Integrable (fun σ => speedSq (updateLaw β Λ σ) V i b) ν.toMeasure ∧
    (∫ σ, speedSq (updateLaw β Λ σ) V i b ∂ν.toMeasure) = speedSq ν V i b := by
  have ht := (gibbs_iff_specification β ν).mp hν.gibbs Λ
  have hi (j) : Integrable (fun σ => V i b j σ ^ 2)
      (specification 2 β Λ ∘ₘ ν.toMeasure) := by
    rw [ht]
    simpa only [sq] using ((hV i b j).mul (hV i b j)).integrable ν
  have hi' (j) : Integrable
      (fun σ => ∫ τ, V i b j τ ^ 2 ∂(updateLaw β Λ σ).toMeasure) ν.toMeasure := by
    have hj := hi j
    rw [Measure.comp_eq_comp_const_apply] at hj
    exact hj.integral_comp
  refine ⟨integrable_finsetSum _ fun j _ => hi' j, ?_⟩
  unfold speedSq
  rw [integral_finsetSum _ fun j _ => hi' j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := integral_specification β Λ ν (hi j)
  rw [ht] at he
  exact he.symm

theorem wall_control (hν : Row β ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) :
    ClipControl (ν.toMeasure.prod (noise I)) (wallSample β Λ S V i b)
      (wallLaw β Λ S V i b) (speedSq ν V i b) := by
  have ht := (gibbs_iff_specification β ν).mp hν.gibbs Λ
  obtain ⟨hi, he⟩ := speedSq_average hν Λ hV i b
  rw [← preserved_prod (μ := noise I) ht, ← he]
  refine ClipControl.compose _ hi fun σ => ?_
  rw [Kernel.prod_apply, Kernel.const_apply]
  exact wall_control_at Λ hS hV i b σ

theorem wallScore_integrable (hν : Row β ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) :
    Integrable (wallScore β Λ S V i b) ν.toMeasure :=
  (wall_control hν Λ hS hV i b).integrable.integral_prod_left

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

open StatisticalMechanics Filter

variable {I : Type} [Fintype I] {Λ : Finset Site} {ν : Law}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis} {r : ℝ}

theorem wallSample_gap (hν : Row β ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (hr : 0 < r) :
    (∫ p, |sampledScore ν S V i b p - wallSample β Λ S V i b p|
      ∂ν.toMeasure.prod (noise I)) ≤
      r * (∫ p, tvDist (scoreLaw ν S V i b p) (wallLaw β Λ S V i b p)
        ∂ν.toMeasure.prod (noise I)) + 2 * speedSq ν V i b / r := by
  rw [two_mul]
  exact (bounded_score_control ν hS hV i b).compare (wall_control hν Λ hS hV i b) hr

/-- Only the prior is replaced. The noise average is taken at the same
configuration on both sides before the absolute value. -/
theorem wallScore_gap (hν : Row β ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (hr : 0 < r) :
    (∫ σ, |noiseScore ν S V i b σ - wallScore β Λ S V i b σ| ∂ν.toMeasure) ≤
      r * (∫ p, tvDist (scoreLaw ν S V i b p) (wallLaw β Λ S V i b p)
        ∂ν.toMeasure.prod (noise I)) + 2 * speedSq ν V i b / r := by
  refine le_trans ?_ (wallSample_gap hν Λ hS hV i b hr)
  have hx := (bounded_score_control ν hS hV i b).integrable
  have hy := (wall_control hν Λ hS hV i b).integrable
  have hz : Integrable (fun p => |sampledScore ν S V i b p - wallSample β Λ S V i b p|)
      (ν.toMeasure.prod (noise I)) := (hx.sub hy).abs
  rw [integral_prod _ hz]
  refine integral_mono_ae (hx.integral_prod_left.sub hy.integral_prod_left).abs
    hz.integral_prod_left ?_
  filter_upwards [hx.prod_right_ae, hy.prod_right_ae] with σ hσ hg
  change |(∫ ξ, sampledScore ν S V i b (σ, ξ) ∂noise I) -
    (∫ ξ, wallSample β Λ S V i b (σ, ξ) ∂noise I)| ≤ _
  rw [← integral_sub hσ hg]
  exact abs_integral_le_integral_abs

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior
end
