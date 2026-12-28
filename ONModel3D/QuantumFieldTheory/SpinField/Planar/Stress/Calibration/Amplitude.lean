module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Normalization

/-!
# A signed test for constant normalization

The criterion uses one arbitrary fixed probe in each cubic type. No sign or
nonvanishing condition is imposed on its leading coefficient. Nonvanishing
of the measured amplitude forces the coefficient to be nonzero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- A signed nonzero antipodal amplitude in units independent of the magnetic
exponent. The test can be formulated on the bare infinite spin law. -/
def HasSignedAmplitude (ν : ProbabilityMeasure (SpinConfiguration 2)) (c : Part) : Prop :=
  ∃ X, Admissible c X ∧ ∃ u : ℝ, u ≠ 0 ∧
    Tendsto (antipodal ν 1 c X) atTop (𝓝 u)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part} {X : Observable}

namespace Calibrated

theorem tendsto_antipodal_unit (h : Calibrated ν Δ B z D) (hX : Admissible c X)
    {l : ℝ} (ht : Tendsto (D.factor c) atTop (𝓝 l)) :
    Tendsto (antipodal ν 1 c X) atTop (𝓝 (Δ * (D.coefficient c X * l))) := by
  have hu := (h.tendsto_antipodal_sub hX).add (ht.const_mul (D.coefficient c X))
  rw [zero_add] at hu
  refine (hu.const_mul Δ).congr fun n => ?_
  rw [h.antipodal_change 1, div_one, sub_add_cancel]

/-- One nonzero limiting measurement determines the positive unit and
establishes nonvanishing of the signed coefficient at the same time. -/
theorem factor_limit_of_amplitude (h : Calibrated ν Δ B z D) (hX : Admissible c X)
    {u : ℝ} (hu : u ≠ 0) (ht : Tendsto (antipodal ν 1 c X) atTop (𝓝 u)) :
    D.coefficient c X ≠ 0 ∧ 0 < Δ⁻¹ * u / D.coefficient c X ∧
      Tendsto (D.factor c) atTop (𝓝 (Δ⁻¹ * u / D.coefficient c X)) := by
  have h₁ : Tendsto (antipodal ν Δ c X) atTop (𝓝 (Δ⁻¹ * u)) :=
    (ht.const_mul Δ⁻¹).congr fun n => (antipodal_dimension ν Δ c X n).symm
  have h₂ := h₁.sub (h.tendsto_antipodal_sub hX)
  rw [sub_zero] at h₂
  have h₃ : Tendsto (fun n => D.coefficient c X * D.factor c n) atTop (𝓝 (Δ⁻¹ * u)) :=
    h₂.congr fun n => sub_sub_cancel _ _
  have hne := mul_ne_zero (inv_ne_zero h.dimension_ne) hu
  have hc : D.coefficient c X ≠ 0 := by
    intro he
    have hz : Tendsto (fun n => D.coefficient c X * D.factor c n) atTop (𝓝 0) := by
      simpa only [he, zero_mul] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    exact hne (tendsto_nhds_unique h₃ hz)
  have hw : Tendsto (D.factor c) atTop (𝓝 (Δ⁻¹ * u / D.coefficient c X)) :=
    (h₃.div_const (D.coefficient c X)).congr fun n => mul_div_cancel_left₀ _ hc
  obtain ⟨_, _, hcal⟩ := h
  have hp := ge_of_tendsto hw (.of_forall fun n => ((hcal c).1 n).le)
  exact ⟨hc, lt_of_le_of_ne hp (div_ne_zero hne hc).symm, hw⟩

theorem factor_limit_iff_signed (h : Calibrated ν Δ B z D) (c : Part) :
    (∃ l : ℝ, 0 < l ∧ Tendsto (D.factor c) atTop (𝓝 l)) ↔ HasSignedAmplitude ν c := by
  constructor
  · rintro ⟨l, hl, ht⟩
    have hV := admissible_template Δ B z (D.base c) c
    have hu := h.tendsto_antipodal_unit hV ht
    have hd := h.dimension_ne
    obtain ⟨_, _, hcal⟩ := h
    rw [(hcal c).2.2.2.1, one_mul] at hu
    exact ⟨_, hV, _, mul_ne_zero hd hl.ne', hu⟩
  · rintro ⟨X, hX, u, hu, ht⟩
    exact ⟨_, (h.factor_limit_of_amplitude hX hu ht).2⟩

end Calibrated

namespace Construction

open Scaling QFTInfra.CFT

variable {S : LatticeFamily} {μ : FieldLaw 2} {K : Kernel 2}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {l : Part → ℝ}

/-- The two signed-amplitude tests on the bare state characterize constant
normalization of the given lattice realization. -/
theorem IsLatticeStressTensor.exists_constant_iff_signed
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S) :
    (∃ l, HasConstantNormalization ν S z Δ B G T D l) ↔
      ∀ c, HasSignedAmplitude ν c := by
  constructor
  · rintro ⟨l, hl⟩ c
    exact (h.calibrated.factor_limit_iff_signed c).mp
      ⟨l c, hl.positive c, hl.convergence c⟩
  · intro hu
    choose l hp ht using fun c => (h.calibrated.factor_limit_iff_signed c).mpr (hu c)
    exact ⟨l, h.constant_of_tendsto hS hp ht⟩

/-- Every admissible observable, including probes of zero leading coefficient,
has the corresponding unscaled amplitude. -/
theorem IsLatticeStressTensor.probe_amplitude
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hl : HasConstantNormalization ν S z Δ B G T D l) (hX : Admissible c X) :
    Tendsto (antipodal ν 1 c X) atTop (𝓝 (Δ * (D.coefficient c X * l c))) :=
  h.calibrated.tendsto_antipodal_unit hX (hl.convergence c)

end Construction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
