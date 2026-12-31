module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Screen
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Result

/-! Uniqueness for the full Gibbs specification at summable temperatures
and in any nonzero homogeneous field. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

open MeasureTheory

/-- A finite susceptibility forces uniqueness among all Gibbs states.
The same law is seen in every fixed window for arbitrary exterior spins. -/
theorem unique_of_summable (N : ℕ+) (hN : 2 ≤ N.val) (β : ℝ)
    (hβ : 0 < β) (hs : β ∉ divergenceSet N) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β ν ∧
      (∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → μ = ν) ∧
      UniformLimit β ν := by
  let a : Fin N := ⟨1,hN⟩
  have ha : a ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [a])
  exact Window.zero hβ hs ha (screen hN hβ le_rfl (fun _ => hs) ha)

/-- A nonzero constant field selects a unique Gibbs state at every
positive inverse temperature. No invariance is imposed on this state. -/
theorem unique_in_field (N : ℕ+) (hN : 2 ≤ N.val) (β : ℝ) (hβ : 0 < β)
    (e : Spin N) (h : ℝ) (hh : 0 < h) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), ExternalField.IsFieldGibbs β e h ν := by
  let a : Fin N := ⟨1,hN⟩
  have ha : a ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [a])
  exact Window.field hβ hh ha (screen hN hβ hh.le (fun he => (hh.ne' he).elim) ha) e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
