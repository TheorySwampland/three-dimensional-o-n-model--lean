module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Direction
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Center
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Definition
import Mathlib.Tactic.Positivity

/-! A lift of the two central coordinates in the rotated frame.
One squared radius is moved towards the boundary, retaining its
phase up to the same sign choice as the spin lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real

def bump (C δ : ℝ) (neg : Bool) (q : Bool → ℂ) (p : Bool) :=
  if p then Push.signed neg ((√((1-δ)*‖q true‖^2+δ*C^2):ℂ)*(Normal.parts (q true)).2)
  else (√(1-δ):ℂ)*q false
def rotate (θ : ℝ) (q : Bool → ℂ) (p : Bool) :=
  if p then (cos θ:ℂ)*q true - (sin θ:ℂ)*q false
  else (sin θ:ℂ)*q true + (cos θ:ℂ)*q false
def lift (C δ θ : ℝ) (neg : Bool) (q : Bool → ℂ) := rotate (-θ) (bump C δ neg (rotate θ q))
def energy (q : Bool → ℂ) := ‖q true‖^2 + ‖q false‖^2
def cost (β : ℝ) := 4 * Real.exp (1/(2*β))

theorem cost_pos (β : ℝ) : 0 < cost β := by unfold cost; positivity

theorem bump_true (C δ : ℝ) (neg : Bool) (q : Bool → ℂ) :
    bump C δ neg q true =
      Push.signed neg ((√((1-δ)*‖q true‖^2+δ*C^2):ℂ)*(Normal.parts (q true)).2) := rfl

theorem bump_false (C δ : ℝ) (neg : Bool) (q : Bool → ℂ) :
    bump C δ neg q false = (√(1-δ):ℂ)*q false := rfl

theorem measurable_bump (C δ : ℝ) (neg : Bool) : Measurable (bump C δ neg) := by
  refine Measurable.of_eval fun p => ?_
  cases p
  · simp only [bump_false]
    exact measurable_const.mul (measurable_pi_apply false)
  simp only [bump_true]
  refine (Push.measurable_signed neg).comp ?_
  exact Measurable.mul (by fun_prop) (measurable_subtypeVal.comp
    (Normal.measurable_parts.snd.comp (measurable_pi_apply true)))

theorem continuous_rotate (θ : ℝ) : Continuous (rotate θ) := by
  refine continuous_pi fun p => ?_
  cases p <;> simp only [rotate, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem measurable_rotate (θ : ℝ) : Measurable (rotate θ) := (continuous_rotate θ).measurable

theorem measurable_lift (C δ θ : ℝ) (neg : Bool) : Measurable (lift C δ θ neg) :=
  (measurable_rotate (-θ)).comp ((measurable_bump C δ neg).comp (measurable_rotate θ))

theorem energy_nonneg (q : Bool → ℂ) : 0 ≤ energy q := add_nonneg (sq_nonneg _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
