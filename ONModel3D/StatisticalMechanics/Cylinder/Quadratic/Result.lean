module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Lower
import ONModel3D.StatisticalMechanics.Cylinder.Spread.Moment

/-! Longitudinal and one-site harmonic lower tails for blocks up to
both the square root of the width and the total field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

variable {N : ℕ+} {β : ℝ}

theorem longitudinal (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (P : ℕ) : Longitudinal N β P := by
  obtain ⟨K,hK,hg⟩ := Spread.local_bound N hβ P
  exact longitudinal_of_local hN hβ hm hK hg

theorem lower (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    {j : Fin N} (hj : j ≠ 0) (P : ℕ) : Lower j β P :=
  lower_of_longitudinal hβ hm hj (longitudinal hN hβ hm P)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
