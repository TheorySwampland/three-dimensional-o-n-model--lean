module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition

/-! The mixed third moment in one column of the easy-plane graph. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

variable {I : Type} {N : ℕ+}

def triple (L : ((I → Spin N) → ℝ) → ℝ) (a b : Fin N) (i j : I) : ℝ :=
  L (fun τ => (τ i).val a * (τ i).val b * (τ j).val b)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
