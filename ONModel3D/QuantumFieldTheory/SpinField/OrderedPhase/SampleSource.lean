module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Envelope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.GreenScale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Projection
import Mathlib.Data.Finsupp.Indicator

/-! The normalized vector test on a finite set of sites. Under a
stationary law, subtracting its expectation is exactly the finite
sum of the centered lattice field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Infrared

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : Scale}

def sampleSource (R : Scale) (f : SpinTest N) (S : Finset Site) : Source N :=
  Finsupp.indicator S fun x _ => f (samplePoint R x)

def scaledSource (R : Scale) (f : SpinTest N) (S : Finset Site) : Source N :=
  R.val ^ (-(5 : ℝ) / 2) • sampleSource R f S

theorem sampleSource_support (R : Scale) (f : SpinTest N) (S : Finset Site) :
    (sampleSource R f S).support ⊆ S := Finsupp.support_indicator_subset _ _

theorem sampleSource_apply (R : Scale) (f : SpinTest N) {S : Finset Site}
    {x : Site} (hx : x ∈ S) : sampleSource R f S x = f (samplePoint R x) :=
  Finsupp.indicator_of_mem hx _

theorem couple_sampleSource (R : Scale) (f : SpinTest N) (S : Finset Site)
    (σ : SpinConfiguration N) :
    couple (sampleSource R f S) σ = ∑ x ∈ S, ⟪f (samplePoint R x),(σ x).val⟫_ℝ := by
  rw [couple,pair_eq_sum _ _ (sampleSource_support _ _ _)]
  exact Finset.sum_congr rfl fun x hx => by rw [sampleSource_apply R f hx]

theorem centered_scaledSource (ht : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (f : SpinTest N) (S : Finset Site) (σ : SpinConfiguration N) :
    centered ν (scaledSource R f S) σ = ∑ x ∈ S, atom v R σ x f := by
  have hi (x : Site) : Integrable (fun τ : SpinConfiguration N =>
      ⟪f (samplePoint R x),(τ x).val⟫_ℝ) ν.toMeasure :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_spin N x)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [centered,scaledSource,couple_smul,couple_sampleSource,atom_apply,inner_sub_right]
  rw [integral_const_mul,integral_finsetSum _ (fun x _ => hi x),← mul_sub,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_inner (integrable_spin ν x),mean_spin_eq ht,hv]

theorem tendsto_centered_scaledSource (ht : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (f : SpinTest N) (σ : SpinConfiguration N) :
    Tendsto (fun S => centered ν (scaledSource R f S) σ) atTop (𝓝 (fluctuation v R σ f)) := by
  simp only [centered_scaledSource ht hv]
  exact (hasSum_atom v R σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) f)

theorem exists_scaledSource_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ+) (R : Scale), 1 ≤ R.val → ∀ (f : SpinTest N) (S : Finset Site),
      greenForm (scaledSource R f S) ≤ C * (sampleSeminorm N f)^2 := by
  obtain ⟨C,hC,H⟩ := exists_greenForm_normalized_bound
  have hD := sampleConstant_pos
  refine ⟨C * (sampleConstant^2 + sampleConstant),by positivity,?_⟩
  intro N R hR f S
  refine H _ _ _ hR hD.le (apply_nonneg _ _) N (sampleSource R f S) ?_ ?_
  · refine le_trans (le_of_eq ?_) (sum_norm_sample_le hR f (sampleSource R f S).support)
    exact Finset.sum_congr rfl fun x hx => by rw [sampleSource_apply R f (sampleSource_support _ _ _ hx)]
  · refine le_trans (le_of_eq ?_) (sum_norm_sample_sq_le hR f (sampleSource R f S).support)
    exact Finset.sum_congr rfl fun x hx => by rw [sampleSource_apply R f (sampleSource_support _ _ _ hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
