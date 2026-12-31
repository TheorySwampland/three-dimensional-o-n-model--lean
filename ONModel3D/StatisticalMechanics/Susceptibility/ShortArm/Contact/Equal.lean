module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Draw

/-! For a mark configuration of nonzero weight, the endpoint product
on a connected path is the product of the absolute coordinates. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open ExternalField.Decay (target)

theorem conn_eq {x y : Site} {B A : Finset Flag.Bond} {β : ℝ} {t : Site → ℝ}
    (hβ : 0 ≤ β) (hA : A ⊆ B) (hw : Flag.weight β B t A ≠ 0) (hc : Flag.conn A x y) :
    |t x| * |t y| = t x * t y := by
  have hs : 0 ≤ t x ↔ 0 ≤ t y := by
    apply Flag.conn_iff hc (P := fun z => 0 ≤ t z)
    intro e he
    rcases (mul_pos_iff.mp (Flag.open_pos hβ hw (hA he) he)) with h | h
    · exact iff_of_true h.1.le h.2.le
    exact iff_of_false h.1.not_ge h.2.not_ge
  rw [← abs_mul, abs_of_nonneg]
  by_cases hx : 0 ≤ t x
  · exact mul_nonneg hx (hs.mp hx)
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge (mt hs.mpr hx))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
