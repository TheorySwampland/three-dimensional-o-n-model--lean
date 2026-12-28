module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Speed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Two ordered motions of a smooth magnetic window

The order is that of the score expansion. The first sensor velocity
acts outside the second spatial differential because the profile is
pulled back along the moving rigid frame.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ContDiff

def orient (g : SpinGroup 3) : Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := Grid.turn g
    map_add' := fun x y => congrArg WithLp.ofLp
      (map_add g.val (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    map_smul' := Grid.turn_smul g
  }

def generator (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X : Motion) (y : Point 2) : ℝ :=
  fderiv ℝ W.value (orient g⁻¹ y) (orient g⁻¹ (speed k x X y))

def orderedProfile (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y : Motion) (y : Point 2) : ℝ :=
  fderiv ℝ (fderiv ℝ W.value) (orient g⁻¹ y)
    (orient g⁻¹ (speed k x X y)) (orient g⁻¹ (speed k x Y y)) +
    fderiv ℝ W.value (orient g⁻¹ y) (orient g⁻¹ (-(speed k x X y ⨯₃ Y.2)))

theorem generator_basis (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X : Motion) (y : Point 2) :
    generator W k g x X y = ∑ a, value (globalProbe x a) X *
      W.profile k (some a) g y := by
  rw [generator, speed_basis, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul]
  rfl

theorem profile_bracket (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y : Motion) (y : Point 2) :
    orderedProfile W k g x Y X y - orderedProfile W k g x X Y y =
      generator W k g x (bracket X Y) y := by
  have h := W.smooth.contDiffAt.isSymmSndFDerivAt (x := orient g⁻¹ y) (by simp)
  rw [orderedProfile, orderedProfile, h (orient g⁻¹ (speed k x Y y)) (orient g⁻¹ (speed k x X y)),
    add_sub_add_left_eq_sub, ← map_sub, ← map_sub, speed_bracket]
  rfl

theorem continuous_speed (k : ℝ) (x : Point 2) (X : Motion) : Continuous (speed k x X) := by
  simp only [show speed k x X = fun y => -(k • velocity X x + y ⨯₃ X.2) from rfl]
  apply Continuous.neg
  apply Continuous.add continuous_const
  apply continuous_pi
  intro i
  simp only [cross_apply]
  fin_cases i <;> dsimp <;> fun_prop

theorem continuous_generator (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X : Motion) : Continuous (generator W k g x X) :=
  ((W.smooth.continuous_fderiv (by simp)).comp (orient g⁻¹).continuous).clm_apply
    ((orient g⁻¹).continuous.comp (continuous_speed k x X))

theorem continuous_orderedProfile (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y : Motion) : Continuous (orderedProfile W k g x X Y) := by
  have hX := (orient g⁻¹).continuous.comp (continuous_speed k x X)
  have hY := (orient g⁻¹).continuous.comp (continuous_speed k x Y)
  have hc : Continuous fun y => -(speed k x X y ⨯₃ Y.2) := by
    have hv := continuous_speed k x X
    apply Continuous.neg
    apply continuous_pi
    intro i
    simp only [cross_apply]
    fin_cases i <;> dsimp <;> fun_prop
  have h₂ := (W.smooth.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have h₁ := W.smooth.continuous_fderiv (by simp)
  exact (((h₂.comp (orient g⁻¹).continuous).clm_apply hX).clm_apply hY).add
    ((h₁.comp (orient g⁻¹).continuous).clm_apply ((orient g⁻¹).continuous.comp hc))

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
