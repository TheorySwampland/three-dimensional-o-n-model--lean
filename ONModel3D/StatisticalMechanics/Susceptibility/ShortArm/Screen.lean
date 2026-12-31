module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit.Result

/-! A single boundary argument for the zero-field summable regime
and for a strictly positive field along any coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

variable {N : ℕ+} {β h : ℝ} {a j : Fin N}

theorem screen (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (haj : a ≠ j) :
    Window.Laplace β a j h := by
  have hf := Orbit.free hβ.le haj h
  have he := Exchange.result hβ.le a
  have ht := Transfer.reach hN hβ hh hs haj
  have hp := Transfer.pairs hN hβ hh hs haj
  exact Limit.laplace hβ haj (Charge.decay hβ haj hf he ht)
    (Compare.of_pairs hβ haj hp) hf he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
