module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Assembly
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Elementary

/-! The variance estimate, research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {N : ℕ+} {a b c : Fin N} {β : ℝ}

/-- The variance of the total square of an outer coordinate at small field and small
anisotropy. -/
theorem varianceBound (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hS : SweepBound hab β c) (hP : PredictionBound hab β) (hT : TailBound hab β)
    (hW : AnisotropyBound (a := a) (b := b) β c) : VarianceBound β a b c :=
  variance_of_input hca hS hP hT hW (levelBound hab hβ.le) (pendantBound hab β a)
    (pendantBound hab β c) (defectBound hab hβ.le hca hcb)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
