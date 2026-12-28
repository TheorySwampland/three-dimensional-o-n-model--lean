module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Conditional means in the free state

The pairing of two conditional means given finitely many spins passes to the
infinite volume along all finite free regions. In one region it is the
pairing of the means on the finite graph. In the infinite volume a bounded
version of the conditional mean is chosen which reads only the given spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter Stress.Fixed Stress.Fixed.Shell
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
open Stiffness.Markov (overlap given)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph vacuum)
open NonGaussian.Bridge.Prediction (density mean observedSites)
open NonGaussian.Threshold (betaChi_pos)
open Slide (raw)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem freeLaw_eq (β : ℝ) (Λ : Finset Site) :
    ExternalField.freeLaw β XY.axis 0 Λ = XY.freeLaw β Λ := by
  refine Subtype.ext ?_
  change (volumeLaw β Λ 0 XY.aligned).toMeasure.tilted
    (fun τ => 0 * ∑ x ∈ Λ, inner ℝ XY.axis.val (τ x).val) = _
  simp only [zero_mul]
  exact tilted_const _ 0

/-- Pairings of conditional means given finitely many spins converge along all
finite free regions. -/
theorem tendsto_overlap_region (hν : IsFreeBoundaryState betaChi ν) (S : Finset Site)
    (F G : C(SpinConfiguration 2, ℝ)) :
    Tendsto (fun Λ => overlap (XY.freeLaw betaChi Λ) S F G) atTop (𝓝 (overlap ν S F G)) := by
  have hl : Tendsto (XY.freeLaw betaChi) atTop (𝓝 ν) := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le (Ω := id) fun S => eventually_ge_atTop S
  have hg : IsGibbsState betaChi ν := by
    have h := NonGaussian.Threshold.state_of_free hν
    exact h.gibbs
  refine Stiffness.Markov.tendsto_overlap
    (κ := Stiffness.Markov.fieldKernel betaChi XY.axis S)
    (Stiffness.Markov.fieldKernel_pos betaChi XY.axis S) (tendsto_const_nhds (x := (0 : ℝ))) hl ?_
    (Stiffness.Markov.fieldKernel_resampled fun H =>
      ExternalField.isFieldGibbs_iff.mp (ExternalField.isFieldGibbs_zero.mpr hg) S H) F G
  filter_upwards [eventually_ge_atTop (neighborhood S)] with Λ hΛ
  refine Stiffness.Markov.fieldKernel_resampled fun H => ?_
  rw [← freeLaw_eq]
  exact ExternalField.integral_fieldResample_volume betaChi XY.axis 0 hΛ 0 _ H

/-- An observable as a function of the spins of a finite region. -/
def inside (Λ : Finset Site) (F : SpinConfiguration 2 → ℝ) (η : ↥Λ → Spin 2) : ℝ :=
  F (fillRegion Λ XY.aligned η)

theorem continuous_inside (Λ : Finset Site) (F : C(SpinConfiguration 2, ℝ)) :
    Continuous (inside Λ F) := F.continuous.comp (continuous_fill Λ XY.aligned)

theorem given_region {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site) (F : C(SpinConfiguration 2, ℝ)) :
    given (XY.freeLaw β Λ) (S : Set Site) F =ᵐ[(XY.freeLaw β Λ).toMeasure]
      fun σ => mean (freeGraph hβ Λ) (observedSites Λ S) (inside Λ F) fun x => σ x.val := by
  let e (σ : SpinConfiguration 2) : ℝ :=
    mean (freeGraph hβ Λ) (observedSites Λ S) (inside Λ F) fun x => σ x.val
  have hc : Continuous e := (NonGaussian.Bridge.Prediction.mean_cont _ _
    (continuous_inside Λ F)).comp (continuous_pi fun x => continuous_apply x.val)
  have hd : DependsOn e (S : Set Site) := fun _ _ h =>
    NonGaussian.Bridge.Prediction.mean_congr _ _ fun x hx =>
      h x.val ((NonGaussian.Bridge.Prediction.mem_observedSites _ _ x).mp hx)
  have hf (η : ↥Λ → Spin 2) : e (fillRegion Λ XY.aligned η) =
      mean (freeGraph hβ Λ) (observedSites Λ S) (inside Λ F) η :=
    NonGaussian.Bridge.Prediction.mean_congr _ _ fun x _ => by simp [fillRegion]
  refine condExp_eq_of_tests (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (measurable_observed hc.measurable hd) fun H hH => ?_
  rw [NonGaussian.Bridge.Prediction.free_integral hβ Λ (F.continuous.fun_mul H.continuous),
    NonGaussian.Bridge.Prediction.free_integral hβ Λ (hc.fun_mul H.continuous)]
  simp only [hf]
  refine congrArg (· / _) (NonGaussian.Bridge.Prediction.mean_projection (freeGraph hβ Λ)
    (observedSites Λ S) (continuous_inside Λ F) (continuous_inside Λ H) ?_)
  intro η ξ
  refine hH fun x hx => ?_
  by_cases h : x ∈ Λ
  · have hm : (⟨x, h⟩ : ↥Λ) ∈ observedSites Λ S :=
      (NonGaussian.Bridge.Prediction.mem_observedSites _ _ _).mpr hx
    simp only [fillRegion, dite_eq_left h, LayerBridge.Capacity.splice, ite_eq_left hm]
  · simp [fillRegion, h]

theorem overlap_region {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site) (F G : C(SpinConfiguration 2, ℝ)) :
    overlap (XY.freeLaw β Λ) S F G =
      (∫ η, mean (freeGraph hβ Λ) (observedSites Λ S) (inside Λ F) η * inside Λ G η *
        density (freeGraph hβ Λ) 1 η ∂LeeYang.prior ↥Λ 2) / vacuum (freeGraph hβ Λ) 1 := by
  rw [Stiffness.Markov.overlap_comm, Stiffness.Markov.overlap_eq]
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      mean (freeGraph hβ Λ) (observedSites Λ S) (inside Λ F) fun x => σ x.val :=
    (NonGaussian.Bridge.Prediction.mean_cont _ _ (continuous_inside Λ F)).comp
      (continuous_pi fun x => continuous_apply x.val)
  refine Eq.trans (integral_congr_ae ((EventuallyEq.rfl (f := G)).mul
    (given_region hβ Λ S F))) ?_
  simp only [Pi.mul_apply]
  rw [NonGaussian.Bridge.Prediction.free_integral hβ Λ (G.continuous.fun_mul hc)]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => ?_))
  have h : (fun x : ↥Λ => fillRegion Λ XY.aligned η x.val) = η := by
    funext x
    simp [fillRegion]
  dsimp only
  rw [h, mul_comm (G _)]
  rfl

/-- A bounded version of the conditional mean which reads only the given spins. -/
theorem exists_mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Set Site)
    (F : C(SpinConfiguration 2, ℝ)) :
    ∃ A : Observable, IsBoundedObservable A ∧ DependsOn A S ∧
      (∀ H, IsBoundedObservable H → DependsOn H S → raw ν H A = raw ν H F) ∧
      ∀ G : C(SpinConfiguration 2, ℝ), raw ν A G = overlap ν S F G := by
  let A (σ : SpinConfiguration 2) : ℝ := max (-‖F‖) (min ‖F‖ (given ν S F σ))
  have hg : Measurable[observed 2 S] (given ν S F) := stronglyMeasurable_condExp.measurable
  have hk : Measurable fun y : ℝ => max (-‖F‖) (min ‖F‖ y) := by fun_prop
  have hm : Measurable[observed 2 S] A := hk.comp hg
  have hA : A =ᵐ[ν.toMeasure] given ν S F := by
    filter_upwards [Stiffness.Markov.abs_condExp_le (μ := ν) S F] with σ hσ
    have h := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le hσ)
    exact (congrArg (max (-‖F‖)) (min_eq_right h.2)).trans (max_eq_right h.1)
  refine ⟨A, ⟨hm.mono (observed_le 2 S) le_rfl, ‖F‖, fun σ => abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg F)) (min_le_left _ _)⟩⟩,
    dependsOn_of_observed hm, fun H hH hd => ?_, fun G => ?_⟩
  · have hF : IsBoundedObservable F := .of_continuous F.continuous
    have h := Stiffness.Markov.integral_mul_condExp (hF.integrable ν)
      (measurable_observed hH.1 hd).stronglyMeasurable ((hF.mul hH).integrable ν)
    rw [Slide.raw_comm ν H F]
    refine Eq.trans (integral_congr_ae ?_) h.symm
    filter_upwards [hA] with σ hσ
    rw [hσ, mul_comm]
    rfl
  · rw [Stiffness.Markov.overlap_comm, Stiffness.Markov.overlap_eq]
    refine integral_congr_ae ?_
    filter_upwards [hA] with σ hσ
    rw [hσ, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
