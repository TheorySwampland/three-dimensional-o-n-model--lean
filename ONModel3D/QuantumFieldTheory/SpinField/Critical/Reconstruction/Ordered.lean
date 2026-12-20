module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Multiplet
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Wick

/-! Ordered positive-time recovery determines the entire labelled
Wick pair. In particular every remaining Wightman field and the
common vacuum are recovered for this same distribution family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open MeasureTheory Filter QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N}

theorem OrderedRecovery.multiplet (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, M 1 l = 0) (hg : D.Growth) : IsWightmanMultiplet D.full :=
  multiplet_of_wick hos (Vacuum.wick_of_ordered hos he) h1 hg

theorem OrderedRecovery.spinLimit (he : D.OrderedRecovery M)
    {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spacing → SpinConfiguration N → Field N}
    {a : ℕ → Spacing} {μ : FieldLaw N}
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (hm : RepresentsMoments μ M) (hos : IsOSMultiplet M)
    (hg : D.Growth) : IsSpinLimit ν F a μ M D.full :=
  spinLimit_of_wick ha hl hd hm hos (Vacuum.wick_of_ordered hos he) hg

theorem OrderedRecovery.unique {D' : Reduced N} (he : D.OrderedRecovery M)
    (he' : D'.OrderedRecovery M) (hos : IsOSMultiplet M) : D.full = D'.full :=
  joint_wick_unique (Vacuum.wick_of_ordered hos he) (Vacuum.wick_of_ordered hos he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
