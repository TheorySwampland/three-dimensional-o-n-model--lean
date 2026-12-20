module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Infimum
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Average.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.AlignedUpdate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Covariance

/-! The aligned laws have a weak cluster point whose every translate
obeys the same projection, surface and first-moment constraints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

open Filter
open scoped Topology

variable {μ κ : ProbabilityMeasure (SpinConfiguration N)}

theorem lowerMean_le_aligned (h : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {x : Site} (hx : x ∈ D) :
    lowerMean i j β μ x ≤ ∫ τ, (square i τ x).val ∂(alignedUpdate h β D μ).toMeasure := by
  rw [integral_aligned_square h β μ hx]
  have hl : BddBelow (Set.range fun S : Finset Site => siteMean i j β μ x (insert x S)) :=
    ⟨0,by rintro _ ⟨_,rfl⟩; exact siteMean_nonneg _ _ _ _ _ _⟩
  have he := ciInf_le hl D
  rw [Finset.insert_eq_of_mem hx] at he
  exact he

theorem constraints_of_limit (h : i ≠ j) (hg : IsGibbsState β μ)
    {u : ℕ → Finset Site} (hu : Tendsto u atTop atTop)
    (ht : Tendsto (fun n => alignedUpdate h β (u n) μ) atTop (𝓝 κ)) :
    AlignedConstraints i j β μ (lowerMean i j β μ) κ := by
  refine AlignedConstraints.of_eventually ht (fun H => Eventually.of_forall fun _ =>
    integral_aligned_pr h β _ μ H.continuous) ?_ ?_
  · intro x
    filter_upwards [hu.eventually (eventually_ge_atTop ({x} : Finset Site))] with n hn
    exact lowerMean_le_aligned h β μ (Finset.singleton_subset_iff.mp hn)
  · intro r F hc hn hd
    filter_upwards [hu.eventually (eventually_ge_atTop (box (r+1)))] with n hs
    exact alignedUpdate_surface h hg r hs hc hn hd

theorem translate_aligned_inverse (h : i ≠ j) (β : ℝ) (ht : IsTranslationInvariant μ)
    (a : Site) (D : Finset Site) :
    translate a (alignedUpdate h β D μ) = alignedUpdate h β (move (-a) D) μ := by
  have he := congrArg (translate a) (translate_alignedUpdate h β ht (-a) D)
  rw [StatisticalMechanics.translate_add,neg_add_cancel,StatisticalMechanics.translate_zero] at he
  exact he.symm

theorem exists_aligned_cluster (h : i ≠ j) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) :
    ∃ κ : ProbabilityMeasure (SpinConfiguration N),
      ∀ a : Site, AlignedConstraints i j β μ (lowerMean i j β μ) (translate a κ) := by
  obtain ⟨κ,φ,hφ,hu⟩ := CompactSpace.tendsto_subseq (fun n => alignedUpdate h β (box n) μ)
  refine ⟨κ,fun a => ?_⟩
  have hv := (Replacement.tendsto_move (-a)).comp
    (Replacement.tendsto_box.comp hφ.tendsto_atTop)
  apply constraints_of_limit h hg hv
  exact (((continuous_translate a).tendsto _).comp hu).congr'
    (Eventually.of_forall fun n => translate_aligned_inverse h β ht a (box (φ n)))

theorem AlignedConstraints.projected_eq {b : Site → ℝ}
    (hc : AlignedConstraints i j β μ b κ) :
    κ.toMeasure.map (pr i j) = μ.toMeasure.map (pr i j) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro H
  rw [integral_map (continuous_pr i j).aemeasurable H.continuous.aestronglyMeasurable,
    integral_map (continuous_pr i j).aemeasurable H.continuous.aestronglyMeasurable]
  exact hc.projection H.toContinuousMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
