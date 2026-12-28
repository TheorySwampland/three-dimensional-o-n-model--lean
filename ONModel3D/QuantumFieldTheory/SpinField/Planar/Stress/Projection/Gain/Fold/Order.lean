module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coefficient comparison in the algebra of folded words
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {U V : Observable} {a b : ℝ}

/-- Both signs are bounded in the folded polynomial cone. -/
structure Dominates (Y X : Observable) : Prop where
  add : Positive (Y + X)
  sub : Positive (Y - X)

namespace Dominates

theorem refl (h : Positive X) : Dominates X X :=
  ⟨h.add h, by rw [sub_self]; exact .zero⟩

theorem zero (h : Positive Y) : Dominates Y 0 :=
  ⟨by rw [add_zero]; exact h, by rw [sub_zero]; exact h⟩

theorem neg (h : Dominates Y X) : Dominates Y (-X) :=
  ⟨by rw [← sub_eq_add_neg]; exact h.sub, by rw [sub_neg_eq_add]; exact h.add⟩

theorem enlarge (h : Dominates Y X) (hU : Positive (U - Y)) : Dominates U X := by
  constructor
  · rw [show U + X = U - Y + (Y + X) by abel]
    exact hU.add h.add
  · rw [show U - X = U - Y + (Y - X) by abel]
    exact hU.add h.sub

theorem smul (h : Dominates Y X) (ha : 0 ≤ a) : Dominates (a • Y) (a • X) :=
  ⟨by rw [← smul_add]; exact h.add.smul ha, by rw [← smul_sub]; exact h.sub.smul ha⟩

theorem weighted (h : Positive X) (ha : |a| ≤ b) : Dominates (b • X) (a • X) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ha
  constructor
  · rw [← add_smul]
    exact h.smul (by linarith)
  · rw [← sub_smul]
    exact h.smul (sub_nonneg.mpr hb)

theorem combine (h : Dominates Y X) (h' : Dominates V U) : Dominates (Y + V) (X + U) := by
  constructor
  · rw [add_add_add_comm]
    exact h.add.add h'.add
  · rw [add_sub_add_comm]
    exact h.sub.add h'.sub

theorem mul (h : Dominates Y X) (h' : Dominates V U) : Dominates (Y*V) (X*U) := by
  constructor
  · have hp := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
      ((h.add.mul h'.add).add (h.sub.mul h'.sub))
    convert hp using 1
    funext ω
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hp := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
      ((h.add.mul h'.sub).add (h.sub.mul h'.add))
    convert hp using 1
    funext ω
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → Observable}
    (h : ∀ i ∈ s, Dominates (g i) (f i)) :
    Dominates (∑ i ∈ s, g i) (∑ i ∈ s, f i) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Positive.sum fun i hi => (h i hi).add
  · rw [← Finset.sum_sub_distrib]
    exact Positive.sum fun i hi => (h i hi).sub

end Dominates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
