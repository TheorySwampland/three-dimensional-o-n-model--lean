module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal

/-! Measurability of the common event and continuity of the two wall actions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp

open ExternalField (Profile unit)

variable {N : ℕ+} {K : Type} [Fintype K]

theorem continuous_action (β : ℝ) (a j : Fin N) (n r : ℕ) (w : Profile N)
    (J : K → ↥(box r) → ℝ) : Continuous (action β a j n r w J) :=
  Wall.add_continuous (Auxiliary.wire_continuous β a (box r) w J) j _ _

omit [Fintype K] in
theorem good_measurable (j : Fin N) (n r : ℕ) : MeasurableSet (good j n r) := by
  simp only [good, Set.ofPred_forall]
  refine Finset.measurableSet_biInter _ fun i _ => measurableSet_le ?_ measurable_const
  exact (((continuous_subtypeVal.comp (continuous_apply i)).sub continuous_const).norm).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp
