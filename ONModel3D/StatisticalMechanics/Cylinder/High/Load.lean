module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Bridge
import Mathlib.Tactic

/-! An endpoint incurs a bounded exchange cost depending only on its incident strength. -/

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

def penalty (D : ℝ) := 4 * Real.exp (8*D) * (D*D)

theorem load_total (hJ0 : ∀ x y, 0 ≤ J x y) (hD : ∀ x, ∑ z, J z x ≤ D)
    (U : Finset V) (x : V) : ∑ z, load J U {x} z ≤ D := by
  refine (Finset.sum_le_sum fun z _ => ?_).trans (hD x)
  rw [Markov.load, Finset.sum_singleton]
  split_ifs
  · exact hJ0 _ _
  exact le_rfl

theorem cost_bound (hJ0 : ∀ x y, 0 ≤ J x y) (hD : ∀ x, ∑ z, J z x ≤ D)
    (U : Finset V) (x y : V) :
    cost J U {x} {y} ≤ 4 * Real.exp (8*D) := by
  rw [Markov.cost]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith only [load_total hJ0 hD U x, load_total hJ0 hD U y]

theorem bridge_bound (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hD : ∀ x, ∑ z, J z x ≤ D) (hM : 0 ≤ M)
    (hf : ∀ i j, J i x ≠ 0 → J j y ≠ 0 → Predict.openKernel J H i j ≤ M) (U : Finset V) :
    cost J U {x} {y} * mean (spins J H) (bridge J H U {x} {y}) ≤ penalty D * M := by
  let a := load J U {x}
  let b := load J U {y}
  have ha : ∀ z, 0 ≤ a z := Markov.load_nonneg hJ0 _ _
  have hb : ∀ z, 0 ≤ b z := Markov.load_nonneg hJ0 _ _
  have hp : 0 ≤ cost J U {x} {y} := by unfold Markov.cost; positivity
  have hd : 0 ≤ D := (Finset.sum_nonneg (fun z _ => hJ0 z x)).trans (hD x)
  rw [mean_bridge hJ0, penalty, mul_assoc _ (D*D)]
  refine le_trans (b := cost J U {x} {y} * ((∑ i, a i) * (∑ j, b j) * M))
    (mul_le_mul_of_nonneg_left ?_ hp) ?_
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hi : a i = 0
    · simp [a] at hi; simp [hi, a]
    by_cases hj : b j = 0
    · simp [b] at hj; simp [hj, b]
    have hi' : i ∉ U ∧ J i x ≠ 0 := by simpa [a, Markov.load] using hi
    have hj' : j ∉ U ∧ J j y ≠ 0 := by simpa [b, Markov.load] using hj
    exact mul_le_mul_of_nonneg_left ((mean_pinned hJ hJ0 hi'.1 j).trans (hf i j hi'.2 hj'.2))
      (mul_nonneg (ha i) (hb j))
  · have ha' := Finset.sum_nonneg (s := Finset.univ) fun i _ => ha i
    have hb' := Finset.sum_nonneg (s := Finset.univ) fun j _ => hb j
    exact mul_le_mul (cost_bound hJ0 hD U x y)
      (mul_le_mul_of_nonneg_right (mul_le_mul (load_total hJ0 hD U x) (load_total hJ0 hD U y)
        hb' hd) hM) (by positivity) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
