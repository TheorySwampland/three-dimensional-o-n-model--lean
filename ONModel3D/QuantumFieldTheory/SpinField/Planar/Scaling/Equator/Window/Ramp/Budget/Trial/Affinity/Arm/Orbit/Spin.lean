module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Root

/-! Rotate arbitrary pin tables through the two roots of an identified graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge.Twist
open MeasureTheory
open Thermal.Ring (identify harmonic_le_pow)
open Thermal.Ring.Patch (root τ)
open Thermal.Length.Wire

namespace Rotation

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (g : NonGaussian.Bridge.Graph V E) (S T : Finset V)
  (a b : V → Circle)

def profile (z : Circle) :=
  joint S T (graphWeight g.left g.right g.coupling) a (fun i => z * b i)

theorem continuous_profile : Continuous (profile g S T a b) :=
  (continuous_joint S T (continuous_graphWeight _ _ _) a).comp
    (continuous_pi fun _ => continuous_id.mul continuous_const)

omit [Fintype V] [Fintype E] in
def tags (e : E) := g.charge e (fixAngles (S ∪ T) (fixAngles S a b) 1)

omit [Fintype V] in
theorem weight (u : Circle) (z : V → Circle) (c : Circle) :
    XY.angleWeight (identify g (root S T)).charge g.coupling (tags g S T a b)
      (Pole.coordinates V (u,z,c)) =
      graphWeight g.left g.right g.coupling
        (fixAngles (S ∪ T) (fixAngles S a (fun i => u * b i)) z) := by
  let v := fixAngles (S ∪ T) (fixAngles S a b) 1
  let w := fixAngles (S ∪ T) (fixAngles S a (fun i => u * b i)) z
  have hw (x : V) : Pole.coordinates V (u,z,c) (root S T x) * v x = w x * c := by
    by_cases hs : x ∈ S
    · simp [Pole.coordinates, root, hs, w, v, fixAngles, mul_comm]
    by_cases ht : x ∈ T
    · simp [Pole.coordinates, root, hs, ht, w, v, fixAngles, mul_right_comm]
    simp [Pole.coordinates, root, hs, ht, w, v, fixAngles]
  have he (e : E) : (identify g (root S T)).charge e (Pole.coordinates V (u,z,c)) *
      tags g S T a b e = w (g.left e) / w (g.right e) := by
    change Pole.coordinates V _ (root S T (g.left e)) /
      Pole.coordinates V _ (root S T (g.right e)) *
      (v (g.left e) / v (g.right e)) = _
    rw [div_mul_div_comm, hw, hw, mul_div_mul_right_eq_div]
  simp only [XY.angleWeight, he]
  rfl

def mass := XY.partition (identify g (root S T)).charge g.coupling (tags g S T a b)

theorem mass_pos : 0 < mass g S T a b := XY.partition_pos _ _ _

theorem mode_eq (n : ℕ) :
    Pole.mode (profile g S T a b) n = FixedCenter.Four.Word.constant
      (identify g (root S T)).charge g.coupling (tags g S T a b) (Pole.source V ^ n) := by
  have hc : Continuous fun θ => ((Pole.source V ^ n) θ : ℂ) *
      (XY.angleWeight (identify g (root S T)).charge g.coupling (tags g S T a b) θ : ℂ) :=
    (continuous_subtypeVal.comp (map_continuous _)).mul
      (Complex.continuous_ofReal.comp (XY.continuous_angleWeight _ _ _))
  rw [FixedCenter.Four.Word.constant, Pole.integral_roots hc]
  simp only [Pole.source_coordinates, weight, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_complex_ofReal]
  rfl

theorem mode_zero : Pole.mode (profile g S T a b) 0 = (mass g S T a b : ℂ) := by
  rw [mode_eq, pow_zero]
  simp only [FixedCenter.Four.Word.constant, (show ∀ θ, (1 : XY.Charge (Option (Option V))) θ = 1 from fun _ => rfl),
    Circle.coe_one, one_mul, integral_complex_ofReal]
  rfl

theorem mode_le (n : ℕ) :
    ‖Pole.mode (profile g S T a b) n‖ ≤ mass g S T a b * τ g S T ^ n := by
  rw [mode_eq, mul_comm]
  refine (Thermal.Ring.phase_bound _ g.nonneg _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (harmonic_le_pow (identify g (root S T)) none (some none) n) (mass_pos _ _ _ _ _).le

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
