module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic

/-! # Constant normalization of a fixed lattice stress tensor -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

variable {l : Part → ℝ}

/-- The change affects both denominators and the numerator at growing width. -/
theorem IsLatticeStressTensor.constant_of_tendsto
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    (hp : ∀ c, 0 < l c) (hw : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c))) :
    HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨_, _, hcal⟩ := h.calibrated
  have hd : ∀ c n, 0 < D.factor c n := fun c => (hcal c).1
  refine ⟨hp, hw, fun a ha => ?_⟩
  obtain ⟨hs, hc⟩ := h.limits a ha
  exact ⟨separated_constantNormalization ha hd hp hw h.reads.1 hs,
    contact_constantNormalization hS hd hp hw ha hc⟩

theorem IsLatticeStressTensor.constant_iff_tendsto
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S) :
    HasConstantNormalization ν S z Δ B G T D l ↔
      (∀ c, 0 < l c) ∧ ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)) :=
  ⟨fun v => ⟨v.positive, v.convergence⟩, fun ⟨hp, hw⟩ => h.constant_of_tendsto hS hp hw⟩

/-- The test can equivalently be applied to the actual antipodal measurements. -/
theorem IsLatticeStressTensor.constant_iff_antipodal
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S) :
    HasConstantNormalization ν S z Δ B G T D l ↔
      ∀ c, 0 < l c ∧ Tendsto (antipodal ν Δ c (template Δ B z (D.base c) (polarization c)))
        atTop (𝓝 (l c)) := by
  refine ⟨fun v c => ⟨v.positive c, h.antipodal_limit v c⟩, fun v => ?_⟩
  obtain ⟨_, _, hcal⟩ := h.calibrated
  exact h.constant_of_tendsto hS (fun c => (v c).1)
    (fun c => (v c).2.congr' ((hcal c).2.1.mono fun _ he => he.symm))

/-- The two response errors can be unrelated. The proof only needs a
summable bound at dyadic scales and gives no rate for the measured factor. -/
theorem IsLatticeStressTensor.constant_of_dyadic
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    {r e : Part → ℕ → ℝ}
    (ht : ∀ c, Tendsto (fun n => r c n * D.factor c n) atTop (𝓝 1))
    (hstep : ∀ c, ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n →
      |r c m - r c n| * D.factor c n ≤ e c n)
    (he : ∀ c, Summable (fun j : ℕ => e c (2 ^ j))) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ c, Tendsto (r c) atTop (𝓝 (l c)⁻¹) := by
  obtain ⟨_, _, hcal⟩ := h.calibrated
  choose l hp hw hr using fun c =>
    exists_factor_limit_of_dyadic (hcal c).1 (ht c) (hstep c) (he c)
  exact ⟨l, h.constant_of_tendsto hS hp hw, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
