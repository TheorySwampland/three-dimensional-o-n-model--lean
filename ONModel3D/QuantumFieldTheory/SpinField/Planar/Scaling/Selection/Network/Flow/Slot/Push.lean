module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Multiply by the local weight before passing to normal measures. The whole inward series then acts by a convergent sum of weighted pushforwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period.Magnetic (N)
open MeasureTheory
open Line

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}

/-- Measures in the local graph norm, represented after multiplication by
the positive weight of each graph. -/
abbrev Mass (F : Frame κ) (u : ℝ) := N (Local F u)

/-- The unnormalized atom corresponding to an individual family. -/
def point (η : Wide) (x : Local F u) : Mass F u :=
  price F η.val x.val • N.dirac x

theorem point_norm (η : Wide) (x : Local F u) : ‖point η x‖ ≤ price F η.val x.val := by
  rw [point,norm_smul_of_nonneg (price_pos _ _ _).le]
  exact mul_le_of_le_one_right (price_pos _ _ _).le (N.norm_dirac_le _)

/-- The local support, the small width, and the fixed weight of the
Laurent circle. -/
structure Room (F : Frame κ) (u : ℝ) (η : Wide) (γ : ℝ) : Prop where
  fit : Fit F
  upper : u < 1/2
  lower : 1/3 ≤ u
  width : η.val ≤ 1/10
  radius : 0 < γ
  small : γ ≤ F.ratio.val^3

namespace Room

variable (h : Room F u η γ)

def multiplier (n : ℕ) (x : Local F u) : ℝ :=
  γ^(n+1) * price F η.val (arm F n x.val) / price F η.val x.val

def budget (F : Frame κ) (n : ℕ) : ℝ :=
  F.ratio.val^3 * max 1 F.cost * Real.exp 2 * (1/4)^n

theorem budget_nonneg (F : Frame κ) (n : ℕ) : 0 ≤ budget F n := by
  have hp : 0 < F.ratio.val := F.ratio.property
  unfold budget
  positivity

theorem measurable_multiplier (n : ℕ) :
    Measurable (multiplier (F := F) (u := u) (η := η) (γ := γ) n) :=
  (((measurable_price F η.val).comp ((measurable_arm F n).comp measurable_subtypeVal)).const_mul _).div
    ((measurable_price F η.val).comp measurable_subtypeVal)

include h in
theorem multiplier_le (n : ℕ) (x : Local F u) :
    |multiplier (η := η) (γ := γ) n x| ≤ budget F n := by
  have hp := pow_pos h.radius (n+1)
  rw [multiplier,abs_of_pos (div_pos (mul_pos hp (price_pos _ _ _)) (price_pos _ _ _)),
    div_le_iff₀ (price_pos _ _ _)]
  exact price_arm h.fit h.upper x.property η.nonneg h.width h.radius.le h.small n

/-- The coefficient corresponding to `n` marks and a dilation by
`n+1` powers of the inverse ratio. -/
def advance (n : ℕ) : Mass F u →L[ℝ] Mass F u :=
  N.push (armLabel h.fit h.upper h.lower n) (multiplier n) (measurable_armLabel _ _ _ n)
    (measurable_multiplier n) (budget_nonneg F n) (h.multiplier_le n)

theorem advance_norm (n : ℕ) : ‖h.advance n‖ ≤ budget F n :=
  N.norm_push_le _ _ _ _ _ _

theorem advance_point (n : ℕ) (x : Local F u) :
    h.advance n (point η x) = γ^(n+1) • point η (armLabel h.fit h.upper h.lower n x) := by
  rw [advance,point,point,map_smul,N.push_dirac,smul_smul,smul_smul]
  exact congrArg (fun c : ℝ => c • N.dirac (armLabel h.fit h.upper h.lower n x))
    (mul_div_cancel₀ _ (price_pos F η.val x.val).ne')

theorem summable : Summable fun n : ℕ => move ((n:ℤ)+1) (h.advance n) := by
  refine Summable.of_norm_bounded (g := budget F)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _) fun n => ?_
  exact (move_norm _ _).trans (h.advance_norm n)

/-- The positive part of the local Laurent kernel. -/
def positive : Line (Mass F u) →L[ℝ] Line (Mass F u) :=
  ∑' n : ℕ, move ((n:ℤ)+1) (h.advance n)

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
