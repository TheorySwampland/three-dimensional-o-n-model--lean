module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TimePlane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Extraction

/-! Joint subsequence selection. All labels and arbitrary full Schwartz
tests use the sequence selected for the vector-valued random field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {μ : FieldLaw N}
  {a : ℕ → Spacing} {M : MomentFamily N}

/-- A positive plateau variance for each component comes for free in
these units. Positivity on every signed test is a separate assertion. -/
theorem exists_joint_subseq (hν : IsCriticalSpinState ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (hc : HasCubicSymmetry ν) (hr : HasTimeReflection ν)
    (hF : IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
      StrictMono k ∧ Vanishing (a ∘ k) ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
      RepresentsMoments μ M ∧ JointConvergence ν (a ∘ k) M jointFilter ∧
      JointReflectionPositive M ∧
      (∀ f : SpinTest N, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
      (∀ i : Fin N, 1 / (N : ℝ) ≤ ∫ ω, (ω (componentTest i plateau))^2 ∂μ.toMeasure) ∧
      μ.toMeasure ≠ Measure.dirac 0 := by
  obtain ⟨k,μ,hk,hl⟩ := he.exists_fieldLimit_subseq hν.stationary hF a
  obtain ⟨M,hm,h⟩ := exists_joint_limit hν.stationary hp he hF hl
  exact ⟨k,μ,M,hk,ha.subseq hk,hl,hm,h,h.positive hr hc,hF.centered_limit hν hl,
    hν.plateau_limit_lower hF (ha.subseq hk) hl, hν.limit_ne_dirac hF (ha.subseq hk) hl⟩

/-- The remaining symmetry and clustering clauses are stated on the full
joint tests, with all mixed words kept on the same field law. -/
theorem JointConvergence.os_of_rotation_cluster (h : JointConvergence ν a M jointFilter)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (hc : HasCubicSymmetry ν) (hr : HasTimeReflection ν) (ha : Vanishing a)
    (hm : RepresentsMoments μ M)
    (hrot : ∀ (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 → ∀ f g : Test 2 n,
      (∀ x, g x = f (fun i => Q.mulVec (x i))) → M n l g = M n l f)
    (hcl : ∀ (n m : ℕ) (l : Fin n → Fin N) (b : Fin m → Fin N)
      (f : Test 2 n) (g : Test 2 m) (ε : ℝ), 0 < ε →
      ∃ R : ℝ, 0 < R ∧ ∀ u : Point 2, u 0 = 0 →
        R ^ 2 < ∑ i : Fin 2, (u i.succ) ^ 2 →
        ∀ t : Test 2 (n + m),
          (∀ x, t x = f (fun i => x (Fin.castAdd m i)) *
            g (fun j => x (Fin.natAdd n j) - u)) →
          ‖M (n + m) (Fin.append l b) t - M n l f * M m b g‖ < ε) :
    IsOSMultiplet M :=
  ⟨hm.normalized,h.reality hc,h.growth ht hp he,h.euclidean_of_rotation ht hp he hc ha hrot,
    h.positive hr hc,h.symmetric,hcl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
