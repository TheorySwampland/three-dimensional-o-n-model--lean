module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Shift

/-! The gain of distant readings is bounded by the prediction in a free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open Posterior (likelihood likelihood_pos likelihood_le_one measurable_likelihood)
open Posterior.Precision
open LayerBridge.Surface (Updates)
open scoped ProbabilityTheory

variable {I : Type} [Fintype I] {g : I → Observable}
    {μ : Grid.Law} {X : Observable} {U Λ S : Finset Site}

private theorem replace (hu : LayerBridge.Surface.Updates β U μ) (hX : IsBoundedObservable X)
    (hg : ∀ i, Continuous (g i)) (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ)
    (p : Sample (SpinConfiguration 2) I) :
    Posterior.Precision.mean μ g X p = Posterior.Precision.mean μ g (gibbsAverage β U X) p := by
  let y := Posterior.Precision.report g p
  have hm := fun i => (hg i).measurable
  have hl : IsBoundedObservable (Posterior.likelihood g y) :=
    ⟨Posterior.measurable_likelihood hm y, 1, fun x =>
      (abs_of_pos (Posterior.likelihood_pos g y x)).trans_le (Posterior.likelihood_le_one g y x)⟩
  have he (σ : SpinConfiguration 2) (η : Pattern 2 U) :
      Posterior.likelihood g y (fillRegion U σ η) = Posterior.likelihood g y σ := by
    have hs (i) : g i (fillRegion U σ η) = g i σ :=
      hd i fun _ hx => dite_eq_right hx
    simp only [Posterior.likelihood, hs]
  change (∫ σ, X σ ∂Posterior.Precision.post μ g y) = ∫ σ, gibbsAverage β U X σ ∂Posterior.Precision.post μ g y
  rw [Posterior.Precision.integral_post μ hm,Posterior.Precision.integral_post μ hm]
  unfold Posterior.posterior
  apply congrArg (· / _)
  refine (hu.integral ((hX.mul hl).integrable μ)).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage β U (fun τ => X τ * Posterior.likelihood g y τ) σ =
    gibbsAverage β U X σ * Posterior.likelihood g y σ
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.mul hl).1,
    ← integral_patternLaw, he, integral_mul_const]

private theorem update_continuous (U : Finset Site) (hX : Continuous X) :
    Continuous (gibbsAverage β U X) := by
  let F : C(SpinConfiguration 2,ℝ) := ⟨X,hX⟩
  change Continuous (fun σ => ∫ τ, F τ ∂(updateLaw β U σ).toMeasure)
  simp only [integral_updateLaw]
  exact continuous_resample β U F

private theorem conditional_bound (hu : LayerBridge.Surface.Updates β U μ) (hX : Continuous X)
    (hg : ∀ i, Continuous (g i)) (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ) :
    (∫ p, Posterior.Precision.mean μ g X p ^ 2 ∂μ.toMeasure.prod (Heat.noise I)) ≤
      ∫ σ, (gibbsAverage β U X σ)^2 ∂μ.toMeasure := by
  let Y := gibbsAverage β U X
  have hy := update_continuous (β := β) U hX
  have hy₂ : Continuous (fun σ => (Y σ)^2) := hy.pow 2
  refine le_trans ?_ (integral_mean μ hg hy₂).le
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (integrable_mean μ hg hy₂) (.of_forall fun p => ?_)
  change Posterior.Precision.mean μ g X p ^ 2 ≤ _
  rw [replace hu (.of_continuous hX) hg hd p]
  have hp := post_probability μ (fun i => (hg i).measurable) (Posterior.Precision.report g p)
  let π : Grid.Law := ⟨Posterior.Precision.post μ g (Posterior.Precision.report g p),hp⟩
  exact Grid.sq_average_le (P := π.toMeasure) ((IsBoundedObservable.of_continuous hy).integrable π)
    ((IsBoundedObservable.of_continuous hy₂).integrable π)

local instance spinBayesNonempty : Nonempty (Spin 2) := ⟨exterior 0 0⟩

private theorem prior_integral (μ : Grid.Law) (S : Finset Site)
    (hX : Integrable X μ.toMeasure) :
    Integrable (fun e => ∫ σ, X σ ∂(Far.prior μ S e).toMeasure) (μ.toMeasure.map (read S)) ∧
      (∫ e, ∫ σ, X σ ∂(Far.prior μ S e).toMeasure ∂μ.toMeasure.map (read S)) =
        ∫ σ, X σ ∂μ.toMeasure := by
  have hm := (continuous_read (N := 2) S).measurable
  have he : condDistrib id (read S) μ.toMeasure ∘ₘ μ.toMeasure.map (read S) = μ.toMeasure :=
    (condDistrib_comp_map hm.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  have hi : Integrable X (condDistrib id (read S) μ.toMeasure ∘ₘ μ.toMeasure.map (read S)) :=
    he.symm ▸ hX
  rw [Measure.comp_eq_comp_const_apply] at hi he
  exact ⟨hi.integral_comp,(Kernel.integral_comp hi).symm.trans (by rw [he])⟩

/-- Conditional Jensen after resampling a strictly interior block. -/
theorem gain_le (hi : neighborhood U ⊆ Λ) (hs : Disjoint S U)
    (hX : Continuous X) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ) :
    Far.gain (law β Λ) S g X ≤ ∫ σ, gibbsAverage β U X σ ^ 2 ∂(law β Λ).toMeasure := by
  have hY := IsBoundedObservable.of_continuous (update_continuous (β := β) U hX)
  obtain ⟨hi',he⟩ := prior_integral (law β Λ) S ((Grid.bounded_sq hY).integrable _)
  rw [← he]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    hi' ?_
  filter_upwards [pin_invariant (β := β) hi hs] with e h
  exact conditional_bound (μ := Far.prior (law β Λ) S e) h hX hg hd

end

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open WallGate (Cost)

variable {X : Observable} {C : ℝ} {x : Site} {Λ : Finset Site} {r : ℕ}

private theorem compare (hβ : 0 ≤ β) (hr : 1 ≤ r) (hl : move x (box (5*r)) ⊆ Λ) (hC : 0 < C)
    (hc : WallGate.Cost β (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hd : DependsOn X (box r : Set Site)) :
    (∫ σ, |X (shift x σ)| ∂(law β Λ).toMeasure) ≤ C * ∫ σ, |X σ| ∂(freeCube β r).toMeasure := by
  let D := move x (box (4*r))
  have hD : D ⊆ Λ := (Finset.map_subset_map.mpr (Cut.box_subset (by omega))).trans hl
  have hx : x ∈ Λ := hD (by simpa only [add_zero] using
    (mem_move x (0:Site)).mpr (Displacement.origin_mem (4*r)))
  have H : WallGate.Family Λ (fun _ : Unit => D) (fun _ => move x (box r))
      (fun _ => move x (cubeWall (4*r))) :=
    ⟨fun _ => hD,fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hm := H.bounded_estimate hβ ⟨x,hx⟩
    (C := fun _ => C) (F := fun _ => X ∘ shift x) (fun _ => hC) (fun _ => hc.move_by x)
    (fun _ => hX.translate x) (fun _ => shift_dependsOn hd x)
  simp only [Fintype.prod_unique,Function.comp_apply] at hm
  refine hm.trans_eq ?_
  exact congrArg (C * ·) (Detect.shifted_integral hX.1.abs x (box (4*r)))

/-- Bound the second moment by the uniform envelope times the first
absolute prediction in a free cube of fixed relative width. -/
theorem square_le (hβ : 0 ≤ β) (hr : 1 ≤ r) (hl : move x (box (5*r)) ⊆ Λ) (hC : 0 < C)
    (hc : WallGate.Cost β (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hd : DependsOn X (box r : Set Site))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ σ, |gibbsAverage β (box (r-1)) X σ| ≤ B) :
    (∫ σ, gibbsAverage β (move x (box (r-1))) (X ∘ shift x) σ ^ 2 ∂(law β Λ).toMeasure)
      ≤ B * (C * prediction β X r) := by
  let Y := gibbsAverage β (box (r-1)) X
  have hY : IsBoundedObservable Y := bounded_update hX _
  have hy : DependsOn Y (box r : Set Site) :=
    (wall_dependsOn hr hX.1 hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [← gibbsAverage_shift hX.1,prediction_wall hX.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare hβ hr hl hC hc hY hy) hB)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
    (((hY.translate x).integrable _).abs.const_mul B) (.of_forall fun σ => ?_)
  change Y (shift x σ) ^ 2 ≤ B * |Y (shift x σ)|
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far
end
