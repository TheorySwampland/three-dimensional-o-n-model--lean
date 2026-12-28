module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Represent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Envelope

/-! Assemble the three measures on the common energy and spin space.
Finite positivity is exact, including the prescribed singlet floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter MeasureTheory
open Finsupp (linearCombination)
open Crossing (Spectrum Sector)
open Crossing.Spectrum (partialWave SpinBound)
open scoped Topology

def Fits (p : Sector → Node → ℝ) (μ : Spectrum) : Prop :=
  ∀ g i, Integrable (partialWave (pointAt i)) (μ g) ∧
    (∫ x, partialWave (pointAt i) x ∂μ g) = p g i

variable {p : Sector → Node → ℝ} {μ : Spectrum} {e : ℝ}

theorem exists_fit (hp : ∀ g, Positive g e (p g)) :
    ∃ μ : Spectrum, Fits p μ ∧ SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  choose ν hν using fun g => (hp g).represent
  let μ : Spectrum := fun g => (ν g).map Subtype.val
  have hs (g) : ∀ᵐ x ∂μ g, x ∈ region g e :=
    (ae_map_iff measurable_subtypeVal.aemeasurable (region_closed g e).measurableSet).mpr
      (Eventually.of_forall fun x => x.property)
  refine ⟨μ,?_,fun g => (hs g).mono fun _ hx => hx.1,
    (hs .singlet).mono fun _ hx => hx.2 rfl⟩
  intro g i
  have hm : AEStronglyMeasurable (partialWave (pointAt i)) (μ g) :=
    (continuous_wave (node_interior i).1).aestronglyMeasurable
  have ht : AEMeasurable (Subtype.val : region g e → ℝ × ℕ) (ν g) :=
    measurable_subtypeVal.aemeasurable
  exact ⟨(integrable_map_measure hm ht).mpr (hν g i).1,
    (integral_map ht hm).trans (hν g i).2⟩

theorem Fits.positive (hf : Fits p μ) (hs : SpinBound μ)
    (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) (g : Sector) : Positive g e (p g) := by
  intro c hc
  have hv : ∀ᵐ x ∂μ g, x ∈ region g e := by
    by_cases hg : g = .singlet
    · subst g
      filter_upwards [hs .singlet,he] with x hx hy
      exact ⟨hx,fun _ => hy⟩
    · exact (hs g).mono fun _ hx => ⟨hx,fun heq => (hg heq).elim⟩
  have hn : 0 ≤ ∫ x, ∑ i ∈ c.support, c i * partialWave (pointAt i) x ∂μ g := by
    refine integral_nonneg_of_ae (hv.mono fun x hx => ?_)
    have h := hc ⟨x,hx⟩
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,mode] using h
  rw [integral_finsetSum _ (fun i _ => (hf g i).1.const_mul (c i))] at hn
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,integral_const_mul,
    fun i => (hf g i).2] using hn

theorem Fits.envelope (hf : Fits p μ) : Envelope μ := by
  intro g
  have hs : Tendsto small atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨small_zero,Eventually.of_forall small_pos⟩
  have ht : Tendsto large atTop (𝓝[<] (1:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨large_one,Eventually.of_forall large_lt⟩
  constructor
  · refine hs.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    exact (hf g (.inr (false,n))).1.congr
      (Eventually.of_forall (Crossing.partialWave_real (small_pos n)))
  · refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    exact (hf g (.inr (true,n))).1.congr
      (Eventually.of_forall (Crossing.partialWave_real (large_pos n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
