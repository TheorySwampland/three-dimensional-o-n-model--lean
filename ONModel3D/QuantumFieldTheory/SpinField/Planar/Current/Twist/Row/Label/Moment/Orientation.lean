module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Cut
import Mathlib.Tactic.Abel

/-! Two prescribed positive labels in the difference orientation.
Following the first one may meet a negative label immediately.
Otherwise each output has no more available departures than the input,
even when the two prescribed labels coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge Arm Orientation
open Dipole.Label (cut)
open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

def reversed (p : Charge I) (a d b c : I) :=
  reversePair (reversePair p d c) a b

def swapped [Fintype I] (a d : I) (T : List I) (p : Charge I) (l : List (I × I)) :=
  both T fun b c => orient l (reversed p a d b c)

variable [Fintype I] {a d b c : I} {L T : List I} {p : Charge I}

theorem contact (l : List (I × I)) (ha : a ∈ T)
    (he : p = evaluation a * (labels (d::L) / labels T)) :
    orient l p ≤ swapped a d T p l := by
  obtain ⟨U,hU,hu⟩ := cut_at ha (F := fun b U =>
    legSum U fun c => orient l (reversed p a d b c))
    (fun _ _ => legSum_nonneg fun _ _ => orient_nonneg _ _)
  have hT : labels T = evaluation a * labels U := (hU.map evaluation).prod_eq
  have hp : p = clusters [d] [] U L := by
    rw [he, hT, clusters, labels_cons, labels_cons, labels_nil]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one]
    abel
  refine le_trans ?_ hu
  have h := orient_crossing l [d] [] U L (by simp)
  rw [← hp] at h
  simpa only [Arm.exchanged,legSum_cons,legSum_nil,add_zero,reversed,reverse_contact] using h

section
variable [DecidableEq I] {n : ℤ}

theorem depart_reversal (l : List (I × I)) (hp : AtSite a p n)
    (hn : leg a d ≤ n) (hb : b ≠ a) (hc : c ≠ a) :
    depart a l (fun x w => orient w (reversed (evaluation x * p) x d b c)) ≤
      (degree a l + (1 + (n:ℝ))) * orient l (reversed (evaluation a * p) a d b c) := by
  simp only [reversed, reverse_other p _ c d, reverse_active, orient_inv]
  rw [active_departure l (reverse_active_at (reverse_other_at hp hc d) hb)]
  apply mul_le_mul_of_nonneg_right _ (orient_nonneg l _)
  gcongr
  omega

theorem depart_both (l : List (I × I)) (hp : AtSite a p n)
    (hn : leg a d ≤ n) (ha : a ∉ T) :
    depart a l (fun x w => swapped x d T (evaluation x * p) w) ≤
      (degree a l + (1 + (n:ℝ))) * swapped a d T (evaluation a * p) l := by
  unfold swapped both
  rw [depart_cut a l T (fun b U x w => legSum U
    fun c => orient w (reversed (evaluation x * p) x d b c)), cut_mul]
  refine cut_mono fun b U hU => ?_
  rw [depart_sum a l U (fun c x w => orient w (reversed (evaluation x * p) x d b c)),
    ← legSum_mul]
  have ht : a ∉ b::U := fun h => ha (hU.mem_iff.mpr h)
  exact legSum_mono fun c hc => depart_reversal l hp hn
    (fun h => ht (h ▸ List.mem_cons_self)) (fun h => ht (List.mem_cons_of_mem _ (h ▸ hc)))

end

theorem orient_both (l : List (I × I)) (a d : I) (L T : List I) :
    orient l (evaluation a * (labels (d::L) / labels T)) ≤
      swapped a d T (evaluation a * (labels (d::L) / labels T)) l := by
  classical
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing a with
  | h l ih =>
    by_cases ha : a ∈ T
    · exact contact l ha rfl
    let n := leg a d + multiplicity a L
    have hn : (leg a d : ℤ) ≤ n := le_add_of_nonneg_right
      (by exact_mod_cast multiplicity_nonneg a L)
    have h₀ : (0:ℝ) ≤ (n:ℝ) := (leg_nonneg _ _).trans (by exact_mod_cast hn)
    have hp : AtSite a (labels (d::L) / labels T) n := by
      intro z
      change labels (d::L) (Pi.mulSingle a z) / labels T (Pi.mulSingle a z) = _
      rw [labels_at, labels_at, multiplicity_zero ha, zpow_zero, div_one]
      rfl
    apply le_of_mul_le_mul_left _
      (add_pos_of_nonneg_of_pos (degree_nonneg a l) (add_pos_of_pos_of_nonneg zero_lt_one h₀))
    rw [← active_departure l hp]
    exact le_trans (depart_mono a l (fun x w hw => ih w hw x)) (depart_both l hp hn ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
