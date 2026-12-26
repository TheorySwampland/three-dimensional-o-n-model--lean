module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Assembly
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Estimate

/-! The variance estimate on the side of small magnetization, center/sequence.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

variable {N : ℕ+} {a b c : Fin N} {β : ℝ}

theorem lower (hN : 8 ≤ N.val) (hβ : 0 < β) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Pressure.Lower β a b c := by
  obtain ⟨C,hC,hI⟩ := Precise.exists_estimate hab hβ
  exact lower_of_bounds hN hβ hab hac hbc (Scan.expense_bound hβ hab hac hbc)
    (Sweep.of_estimate_bound hβ hab hac.symm hbc.symm hC hI)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
