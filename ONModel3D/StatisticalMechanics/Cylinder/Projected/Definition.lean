module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Combined
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Translation

/-! Character projection of the vacuum-normalized twisted trace.
The parameter m counts half the transfer steps of the cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

open MeasureTheory
open scoped ComplexConjugate

variable {N d L : ℕ+}

def F (β b : ℝ) (R : Action N d) (m : ℕ) (y : Square L) : ℂ :=
  ∫ g, conj (LinearMap.trace ℂ _ (R g)) * Spectral.twist β b m (Copy.combined g y)
    ∂Character.haar (GroupO N)

def summand (β b : ℝ) (R : Action N d) (E : ℝ) (g : GroupO N) (y : Square L) : ℂ :=
  conj (LinearMap.trace ℂ _ (R g)) *
    LinearMap.trace ℂ _ (Character.action N L β b E g * Copy.pull N L β b E y)

def component (β b : ℝ) (R : Action N d) (E : ℝ) (y : Square L) : ℂ :=
  ∫ g, summand β b R E g y ∂Character.haar (GroupO N)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
