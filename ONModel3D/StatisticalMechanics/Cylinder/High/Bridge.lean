module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Margin
import Mathlib.Tactic

/-! Averaging the kernels in the random boundary field only removes paths from the original kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open LeeYang (mean prior partition)
open Stiffness
open Stiffness.Markov (outer spins moment continuous_outer continuous_spins bridge cost load off rest vectors)
open LayerBridge.Capacity (splice)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {S A B U : Finset V} {x y : V} {D M : ℝ}

open Predict (openKernel avoidKernel)

def pinned (J : V → V → ℝ) (H : V → SpinSpace N) (U : Finset V)
    (x y : V) (σ : V → Spin N) :=
  openKernel (off J (U : Set V)) (rest J H U (vectors σ)) x y

theorem continuous_pinned (hJ0 : ∀ x y, 0 ≤ J x y) (H : V → SpinSpace N)
    (U : Finset V) (x y : V) : Continuous (pinned J H U x y) :=
  (Markov.continuous_openKernel (Markov.off_nonneg hJ0 _) x y).comp
    ((Markov.continuous_rest J H U).comp Markov.continuous_vectors)

theorem pinned_splice (U : Finset V) (x y : V) (η σ : V → Spin N) :
    pinned J H U x y (splice U η σ) = pinned J H U x y σ := by
  have he : rest J H U (vectors (splice U η σ)) = rest J H U (vectors σ) := by
    funext i
    unfold Markov.rest
    split_ifs
    · rfl
    · exact congrArg (H i + ·) (Finset.sum_congr rfl fun z hz => by
        simp only [vectors, splice, ite_eq_left hz])
  rw [pinned, pinned, he]

theorem mean_pinned (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hi : x ∉ U) (y : V) :
    mean (spins J H) (pinned J H U x y) ≤ openKernel J H x y := by
  have hz := (LeeYang.partition_pos (continuous_spins J H)).ne'
  refine le_trans (b := avoidKernel J H U x y) (le_of_eq ?_) (Predict.avoidKernel_le hJ0 _ _)
  rw [LeeYang.mean, outer_test hJ U (continuous_pinned hJ0 _ _ _ _) (pinned_splice U x y)]
  have hi' := Predict.integral_openKernel (h := H) hJ hi y
  simp only [Predict.vacuum_one, Predict.energyOf_eq_spins] at hi'
  simp only [exp_outer hJ U, mul_comm (openKernel _ _ _ _), pinned]
  rw [hi', mul_div_cancel_left₀ _ hz]

theorem mean_bridge (hJ0 : ∀ x y, 0 ≤ J x y) (H : V → SpinSpace N)
    (U A B : Finset V) :
    mean (spins J H) (bridge J H U A B) =
      ∑ i, ∑ j, load J U A i * load J U B j * mean (spins J H) (pinned J H U i j) := by
  have hc (i j : V) : Continuous (fun σ =>
      load J U A i * load J U B j * pinned J H U i j σ) :=
    continuous_const.mul (continuous_pinned hJ0 _ _ _ _)
  refine (Predict.mean_sum Finset.univ fun i =>
    continuous_finsetSum _ fun j _ => hc i j).trans ?_
  refine Finset.sum_congr rfl fun i _ =>
    (Predict.mean_sum Finset.univ (fun j => hc i j)).trans ?_
  exact Finset.sum_congr rfl fun j _ => LayerBridge.Capacity.mean_const_mul _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
