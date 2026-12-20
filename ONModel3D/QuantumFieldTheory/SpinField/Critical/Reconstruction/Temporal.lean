module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeGrowth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Spectrum

/-! A single mixed family of time continuations yields all joint
Wightman axioms and the full, contact-compatible Wick pair of the
given Euclidean moments. The real-time family is unique. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily

open MeasureTheory Filter QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {N : ℕ+} {M : MomentFamily N} (P : TimeFamily N)

def distribution (hos : IsOSMultiplet M) (he : P.Edges M) : JointDistribution 2 (Fin N) :=
  (P.reduced (Vacuum.timeFamily_supported hos he)).full

theorem wick (hos : IsOSMultiplet M) (he : P.Edges M) :
    IsJointWickPair M (P.distribution hos he) :=
  Vacuum.wick_of_ordered hos (P.ordered (Vacuum.timeFamily_supported hos he) he)

theorem unique (hos : IsOSMultiplet M) (he : P.Edges M)
    {W : JointDistribution 2 (Fin N)} (hw : IsJointWickPair M W) :
    P.distribution hos he = W :=
  joint_wick_unique (P.wick hos he) hw

theorem multiplet (hos : IsOSMultiplet M) (he : P.Edges M) (hu : P.Uniform)
    (h1 : ∀ l, M 1 l = 0) : IsWightmanMultiplet (P.distribution hos he) :=
  Reduced.multiplet_of_wick hos (P.wick hos he) h1
    (P.growth (Vacuum.timeFamily_supported hos he) he hu hos h1)

theorem spinLimit (hos : IsOSMultiplet M) (he : P.Edges M) (hu : P.Uniform)
    {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spacing → SpinConfiguration N → Field N}
    {a : ℕ → Spacing} {μ : FieldLaw N}
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (hm : RepresentsMoments μ M) :
    IsSpinLimit ν F a μ M (P.distribution hos he) :=
  spin_limit_of_joint ha hl hd hm hos (P.wick hos he)
    (P.multiplet hos he hu (moment_one_zero hm hd.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
end
