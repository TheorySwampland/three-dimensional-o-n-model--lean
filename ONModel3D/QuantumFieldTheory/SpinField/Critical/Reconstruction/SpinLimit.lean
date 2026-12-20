module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointFamily
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Temporal

/-! Joint reconstruction on the given Euclidean subsequence. The
construction does not pass to a further subsequence or choose different
spacings, spectral cutoffs or Hilbert spaces for different labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation Filter MeasureTheory QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) (hd : ChartDensity M K) (hos : IsOSMultiplet M)

def distribution (h1 : ∀ l, M 1 l = 0) : JointDistribution 2 (Fin N) :=
  (family A hd).distribution hos (edges A hd h1)

theorem wick (h1 : ∀ l, M 1 l = 0) : IsJointWickPair M (distribution A hd hos h1) :=
  (family A hd).wick hos (edges A hd h1)

theorem multiplet (h1 : ∀ l, M 1 l = 0) :
    IsWightmanMultiplet (distribution A hd hos h1) :=
  (family A hd).multiplet hos (edges A hd h1) (uniform A hd) h1

theorem unique (h1 : ∀ l, M 1 l = 0) {W : JointDistribution 2 (Fin N)}
    (hw : IsJointWickPair M W) : distribution A hd hos h1 = W :=
  joint_wick_unique (wick A hd hos h1) hw

variable {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N}

theorem spinLimit (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hn : IsNondegenerate μ) (hm : RepresentsMoments μ M) :
    IsSpinLimit ν F a μ M (distribution A hd hos (moment_one_zero hm hn.1)) :=
  (family A hd).spinLimit hos (edges A hd (moment_one_zero hm hn.1)) (uniform A hd) ha hl hn hm

include A hd hos in
theorem exists_spinLimit (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hn : IsNondegenerate μ) (hm : RepresentsMoments μ M) :
    ∃ W : JointDistribution 2 (Fin N), IsSpinLimit ν F a μ M W :=
  ⟨_,spinLimit A hd hos ha hl hn hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
