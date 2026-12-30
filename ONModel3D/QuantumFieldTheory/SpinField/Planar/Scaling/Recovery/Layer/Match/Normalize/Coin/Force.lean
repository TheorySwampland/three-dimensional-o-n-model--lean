module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Trial
import Mathlib.Tactic.Ring

/-! Forcing one private coin moves the repeated estimate only in the
corresponding coordinate. The two endpoints have an exact separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin

open Recovery.Letter
open Recovery.Letter.Harmonic (estimate)
open Finset Function

variable {I : Type} [DecidableEq I] {n : ℕ} {s : ℝ}

def gap (n : ℕ) (s : ℝ) := 8 / (n*s)

theorem gap_pos (hn : 0 < n) (hs : 0 < s) : 0 < gap n s := by
  unfold gap
  positivity

def force (s : ℝ) (j : Fin n × I) (y : Fin n → I → Bool) (b : Bool) :=
  estimate s (curry (update (uncurry y) j b))

theorem force_diff (s : ℝ) (j : Fin n × I) (y : Fin n → I → Bool) :
    force s j y true - force s j y false = gap n s • Pi.single j.2 (1:ℝ) := by
  obtain ⟨k,i⟩ := j
  funext l
  simp only [force,estimate,Draw.sample,Pi.sub_apply,← sum_sub_distrib,curry_apply]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · by_cases hl : l = i
    · subst l
      simp only [update_self,Harmonic.weight,Tag.sign,ite_true,Bool.false_eq_true,ite_false,
        Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,gap]
      ring
    · have hj : (k,l) ≠ (k,i) := fun h => hl (congrArg Prod.snd h)
      simp [update_of_ne hj,Pi.single_eq_of_ne hl]
  · intro r _ hr
    have hj : (r,l) ≠ (k,i) := fun h => hr (congrArg Prod.fst h)
    rw [update_of_ne hj,update_of_ne hj,sub_self]

variable [Fintype I]

theorem force_distance (s : ℝ) (j : Fin n × I) (y : Fin n → I → Bool) (hs : 0 < s) :
    ‖force s j y true - force s j y false‖ = gap n s := by
  rw [force_diff,norm_smul,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_pos (gap_pos (Fin.pos j.1) hs)]

theorem force_le (hs : 0 < s) (j : Fin n × I) (y : Fin n → I → Bool) (b : Bool) :
    ‖force s j y b - estimate s y‖ ≤ gap n s := by
  have he : force s j y (uncurry y j) = estimate s y := by
    rw [force,update_eq_self,curry_uncurry]
  rw [← he]
  cases h : uncurry y j <;> cases b
  · rw [sub_self,norm_zero]
    exact (gap_pos (Fin.pos j.1) hs).le
  · exact (force_distance s j y hs).le
  · rw [norm_sub_rev]
    exact (force_distance s j y hs).le
  · rw [sub_self,norm_zero]
    exact (gap_pos (Fin.pos j.1) hs).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin
end
