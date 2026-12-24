module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Link
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Result

/-! Variances of functions which do not read the sign of one spin coordinate,
uniform-phase-diagram/center/sign.md, equations (1) and (2). The visible
coordinates may have matrix couplings of norm at most the hidden coupling and
concave one-site potentials. The hidden coordinate sees no field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a : Fin N}

theorem gram_table (M : Model I E a) : Gram M.table := fun _ r v hc _ =>
  Wick.split_form_le M.table_symm M.table_nonneg (fun i => (hc i).le) r v

theorem variance_le_pair (hN : 2 ≤ N.val) (M : Model I E a) : PairBound M :=
  pairBound_of_gram hN M (gram_table M)

theorem variance_le_sphere (hN : 2 ≤ N.val) (M : Model I E a) : SphereBound M :=
  sphereBound_of_gram hN M (gram_table M)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
