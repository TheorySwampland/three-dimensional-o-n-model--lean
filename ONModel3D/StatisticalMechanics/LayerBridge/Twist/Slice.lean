module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Joint
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction

/-! Conditioning on an interface and averaging one uniform angle per
component, ising-ii/annulus/twist.md, lines 84–96, and os/vector/bridge.md,
lines 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open XY (angleWeight continuous_angleWeight partition partition_pos)

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S T O : Finset I} {W V : (I → Circle) → ℝ} {J L : E → ℝ}

def marginal (S : Finset I) (W : (I → Circle) → ℝ) (a : I → Circle) :=
  pinned S W a / ∫ z, W z ∂XY.product I

def joint (S T : Finset I) (W : (I → Circle) → ℝ) (a b : I → Circle) :=
  pinned (S ∪ T) W (fixAngles S a b)

def given (S T : Finset I) (W : (I → Circle) → ℝ) (a b : I → Circle) :=
  joint S T W a b / pinned T W b

def wired (S T : Finset I) (W : (I → Circle) → ℝ) (r : I → K) (a : I → Circle) :=
  ∫ b, given S T W a (b ∘ r) ∂XY.product K

def wiredMass (S T : Finset I) (W : (I → Circle) → ℝ) (r : I → K) (a : I → Circle) :=
  ∫ b, joint S T W a (b ∘ r) ∂XY.product K

theorem joint_one (S T : Finset I) (W : (I → Circle) → ℝ) :
    joint S T W 1 1 = pinned (S ∪ T) W 1 := by
  have he : fixAngles S 1 1 = (1 : I → Circle) := by funext i; simp [fixAngles]
  rw [joint,he]

theorem continuous_joint (S T : Finset I) (hW : Continuous W) (a : I → Circle) :
    Continuous (joint S T W a) :=
  (continuous_pinned _ hW).comp ((continuous_fixAngles S).comp
    (continuous_const.prodMk continuous_id))

theorem continuous_given (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (a : I → Circle) : Continuous (given S T W a) :=
  (continuous_joint S T hW a).div (continuous_pinned T hW)
    (fun z => (pinned_pos T hW hp z).ne')

theorem given_mul (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (a b : I → Circle) : given S T W a b * pinned T W b = joint S T W a b :=
  div_mul_cancel₀ _ (pinned_pos T hW hp b).ne'

theorem given_pos (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (a b : I → Circle) : 0 < given S T W a b :=
  div_pos (pinned_pos (S ∪ T) hW hp _) (pinned_pos T hW hp _)

omit [DecidableEq I] in
theorem total_pos (hW : Continuous W) (hp : ∀ z, 0 < W z) :
    0 < ∫ z, W z ∂XY.product I := by
  classical
  rw [← pinned_empty hW 1]
  exact pinned_pos _ hW hp 1

theorem marginal_pos (S : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (a : I → Circle) : 0 < marginal S W a :=
  div_pos (pinned_pos S hW hp a) (total_pos hW hp)

omit [Fintype I] [DecidableEq I] [Fintype K] in
theorem continuous_comp_index (r : I → K) : Continuous (fun b : K → Circle => b ∘ r) :=
  continuous_pi fun i => continuous_apply (r i)

theorem wired_le (S T : Finset I) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (r : I → K) (a : I → Circle) {R : ℝ}
    (hb : ∀ b : K → Circle, pinned T W 1 ≤ Real.exp R * pinned T W (b ∘ r)) :
    wired S T W r a * pinned T W 1 ≤ Real.exp R * wiredMass S T W r a := by
  unfold wired wiredMass
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_mono
    ((((continuous_given S T hW hp a).comp (continuous_comp_index r)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((continuous_joint S T hW a).comp (continuous_comp_index r)).const_mul
      _).integrable_of_hasCompactSupport (.of_compactSpace _)) (fun b => ?_)
  rw [← given_mul S T hW hp a, mul_left_comm (Real.exp R)]
  exact mul_le_mul_of_nonneg_left (hb b) (given_pos _ _ hW hp _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
