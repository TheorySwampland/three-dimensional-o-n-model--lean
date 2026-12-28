module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Angle
import Mathlib.Tactic.Ring

/-! A simultaneous reversal pairs every assignment with one of opposite marked signs.
Fixing both signs retains only the total mass and their mixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {V : Type}

def flip (r : V → Bool) (i : V) := !(r i)

variable [Fintype V] [DecidableEq V]

theorem sum_flip (F : (V → Bool) → ℝ) : ∑ r, F (flip r) = ∑ r, F r :=
  Fintype.sum_bijective flip (show Function.Involutive (flip (V := V)) from
    fun r => funext fun i => Bool.not_not (r i)).bijective _ _ (fun _ => rfl)

theorem half {F : (V → Bool) → ℝ} (h : ∀ r, F (flip r) = F r) (i : V) (c : Bool) :
    2 * (∑ r : V → Bool with r i = c, F r) = ∑ r, F r := by
  let G (r : V → Bool) := if r i = c then F r else 0
  rw [Finset.sum_filter,two_mul]
  change (∑ r, G r) + (∑ r, G r) = _
  conv_lhs => rhs; rw [← sum_flip G]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [G,h,flip]
  cases c <;> cases r i <;> simp

private theorem combine (a b c d : Bool) (t : ℝ) :
    2 * ((if a = c then if b = d then t else 0 else 0) +
      (if (!a) = c then if (!b) = d then t else 0 else 0)) =
        t + sign c * sign d * (sign a * sign b * t) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sign] <;> ring

theorem quarter {F : (V → Bool) → (V → Bool) → ℝ}
    (h : ∀ r s, F (flip r) (flip s) = F r s) (i j : V) (c d : Bool) :
    4 * (∑ r : V → Bool with r i = c, ∑ s : V → Bool with s j = d, F r s) =
      (∑ r, ∑ s, F r s) + sign c * sign d *
        (∑ r, ∑ s, sign (r i) * sign (s j) * F r s) := by
  let G (r s : V → Bool) := if r i = c then if s j = d then F r s else 0 else 0
  have he : (∑ r : V → Bool with r i = c, ∑ s : V → Bool with s j = d, F r s) =
      ∑ r, ∑ s, G r s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r i = c
    · simp only [G,hr,ite_true, Finset.sum_filter]
    simp only [G,hr,ite_false,Finset.sum_const_zero]
  have hg : (∑ r, ∑ s, G (flip r) (flip s)) = ∑ r, ∑ s, G r s := by
    simp_rw [sum_flip (G _)]
    exact sum_flip fun r => ∑ s, G r s
  rw [he]
  calc
    _ = 2 * ((∑ r, ∑ s, G r s) + ∑ r, ∑ s, G (flip r) (flip s)) := by
      rw [hg]
      ring
    _ = _ := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [G,h]
      exact combine (r i) (s j) c d (F r s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
end
