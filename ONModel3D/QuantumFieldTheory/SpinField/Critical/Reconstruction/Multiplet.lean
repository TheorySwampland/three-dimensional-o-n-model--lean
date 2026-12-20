module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.JointCluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Lorentz
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Locality
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Reconstruction

/-! The Wightman fields of the common reduced family. All operators act
on the same cyclic representation, with the internal labels carried
by the ordered words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N}

/-- The uniform OS II bound, with the same constants for all words of
each length and a single choice of constants across all lengths. -/
def Growth (D : Reduced N) : Prop :=
  ∃ (w : ℕ) (A B : ℝ), 0 < w ∧ 0 < A ∧ 0 < B ∧
    ∀ n : ℕ, 0 < n → ∀ (l : Fin n → Fin N) (f : Test 2 n),
      ‖D.full n l f‖ ≤ A * B ^ (n ^ 2) * growthSeminorm (n * w) f

theorem OrderedRecovery.commonVacuum (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, M 1 l = 0) : HasCommonVacuum D.full :=
  Vacuum.hasCommonVacuum D.normalized (he.hermitian hos (he.one_zero hos h1))
    (he.positive hos h1) (Vacuum.locality_of_ordered hos he)

theorem multiplet_of_wick (hos : IsOSMultiplet M) (hw : IsJointWickPair M D.full)
    (h1 : ∀ l, M 1 l = 0) (hg : D.Growth) : IsWightmanMultiplet D.full := by
  have he := D.ordered_of_wick hw
  exact {
    normalized := D.normalized
    hermitian := he.hermitian hos (he.one_zero hos h1)
    growth := hg
    translation := D.translation
    lorentz := wick_lorentz hos hw
    positive := he.positive hos h1
    locality := Vacuum.locality_of_ordered hos he
    cluster := he.cluster hos h1
    spectral := D.spectral
    vacuum := he.commonVacuum hos h1
  }

theorem spinLimit_of_wick {ν : ProbabilityMeasure (SpinConfiguration N)}
    {F : Spacing → SpinConfiguration N → Field N} {a : ℕ → Spacing} {μ : FieldLaw N}
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (hm : RepresentsMoments μ M) (hos : IsOSMultiplet M)
    (hw : IsJointWickPair M D.full) (hg : D.Growth) : IsSpinLimit ν F a μ M D.full :=
  spin_limit_of_joint ha hl hd hm hos hw (multiplet_of_wick hos hw (moment_one_zero hm hd.1) hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
