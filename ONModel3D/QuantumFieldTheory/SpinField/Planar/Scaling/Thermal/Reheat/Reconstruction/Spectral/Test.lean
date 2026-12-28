module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Floor

/-! Countably many planar probes determine the three radial integrals.
A different realizing sequence may be used for each tolerance, sector,
and sample point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Critical Critical.Interaction Filter MeasureTheory
open Crossing (Spectrum Sector Resolution)
open Crossing.Mobius (Interior)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
    {Δ : ℝ} {μ : Spectrum} {ξ : ℂ}

def probes : Set ℂ := (TopologicalSpace.exists_countable_dense_subset {w : ℂ | Interior w}).choose

theorem probes_countable : probes.Countable :=
  (TopologicalSpace.exists_countable_dense_subset {w : ℂ | Interior w}).choose_spec.1

theorem probes_interior {w : ℂ} (hw : w ∈ probes) : Interior w :=
  (TopologicalSpace.exists_countable_dense_subset {w : ℂ | Interior w}).choose_spec.2.1 hw

theorem probes_dense (hξ : Interior ξ) : ξ ∈ closure probes :=
  (TopologicalSpace.exists_countable_dense_subset {w : ℂ | Interior w}).choose_spec.2.2 hξ

def close (μ : Spectrum) (g : Sector) (ξ : ℂ) (k : ℕ) (β : ℝ) (A : Spacing) : Prop :=
  |raw g ξ β A - Crossing.Spectrum.value μ ξ g| ≤ 1 / (k + 1 : ℝ)

def Test (S : LatticeFamily) (P : FieldLaw 2) (μ : Spectrum) : Prop :=
  Envelope μ ∧ ∀ (g : Sector) (w : ℂ), w ∈ probes → ∀ k : ℕ,
    ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z P ∧
      ∃ᶠ j in atTop, close μ g w k (b j) (a j)

private theorem Test.eq_probe (he : Test S P μ) (hS : IsRawField S)
    (hs : Scales P Δ) (g : Sector) (hξ : ξ ∈ probes) :
    ordinate P Δ g ξ = Crossing.Spectrum.value μ ξ g := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  refine ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat ?_
  filter_upwards with k
  obtain ⟨_,_,_,h,hf⟩ := he.2 g ξ hξ k
  exact le_of_tendsto_of_tendsto_of_frequently
    ((raw_limit h hS hs g (probes_interior hξ)).sub_const (Crossing.Spectrum.value μ ξ g)).abs
    tendsto_const_nhds hf

theorem Test.eq (he : Test S P μ) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (g : Sector) (hξ : Interior ξ) :
    ordinate P Δ g ξ = Crossing.Spectrum.value μ ξ g :=
  tendsto_nhds_unique_of_frequently_eq (continuous_ordinate h hS hs g hξ)
    (he.1.continuous hξ g) ((mem_closure_iff_frequently.mp (probes_dense hξ)).mono
      fun _ hw => he.eq_probe hS hs g hw)

theorem Test.resolution (he : Test S P μ) (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) :
    Resolution (componentKernel P 4) Δ μ := by
  refine ⟨fun _ hξ => he.1.integrable hξ,?_,?_,?_⟩
  · intro w hw
    rw [← he.eq h hS hs .singlet hw,← he.eq h hS hs .odd hw,ordinate,ordinate]
    ring
  · intro w hw
    rw [← he.eq h hS hs .singlet hw,← he.eq h hS hs .odd hw,ordinate,ordinate]
    ring
  · exact fun _ hw => he.eq h hS hs .charged hw

theorem envelope_of_resolution (hr : Resolution (componentKernel P 4) Δ μ) : Envelope μ := by
  intro g
  constructor
  · apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r h0 hr'
    exact hr.axis_integrable h0 hr' g
  · apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr' h0
    exact hr.axis_integrable h0 hr' g

theorem test_iff (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) : Test S P μ ↔ Resolution (componentKernel P 4) Δ μ := by
  refine ⟨fun he => he.resolution h hS hs,fun hr => ⟨envelope_of_resolution hr,?_⟩⟩
  intro g w hw k
  refine ⟨b,a,z,h,Eventually.frequently ?_⟩
  have hi := probes_interior hw
  have he : ordinate P Δ g w = Crossing.Spectrum.value μ w g := by
    cases g
    · rw [ordinate,hr.alternate w hi,hr.reverse w hi]
      ring
    · rw [ordinate,hr.alternate w hi,hr.reverse w hi]
      ring
    · exact hr.equal w hi
  have ht := ((raw_limit h hS hs g hi).sub_const (Crossing.Spectrum.value μ w g)).abs
  rw [he, sub_self,abs_zero] at ht
  exact ht.eventually_le_const (by positivity : 0 < 1 / (k+1:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
