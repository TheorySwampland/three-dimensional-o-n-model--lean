module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Family
public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Stop the lifted path at a radius chosen before the sample is drawn.
The parameter `m` can be reduced to fit a logarithmic total field, while
retaining more than half the prescribed number of disjoint boxes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Scatter

open PhaseDiagram
open High (Torus)
open Displacement (separation)
open Posterior (Family Far)

variable {P r R m : ℕ} {L a b d : ℕ+} {x y : Torus a b d}

private theorem centered (n : ℕ+) {z : ℤ} (h : 2*z.natAbs < n.val) :
    (z : ZMod n.val).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by omega,by omega⟩

private theorem reduce (n : ℕ+) (z : ℤ) :
    (z : ZMod n.val).valMinAbs.natAbs ≤ z.natAbs := by
  by_cases h : 2*z.natAbs < n.val
  · rw [centered n h]
  exact (ZMod.natAbs_valMinAbs_le _).trans (by omega)

theorem chart (hs : Selected.Size P L a b d) (hr : 2*R < L.val) :
    Set.InjOn (High.box a b d) (box R : Set Site) := by
  intro u hu v hv he
  have eq (j : Fin 3) (n : ℕ+) (hn : L.val ≤ n.val)
      (h : (u j : ZMod n.val) = (v j : ZMod n.val)) : u j = v j := by
    have h₁ := (Pressure.box_mem_iff _ _).mp hu j
    have h₂ := (Pressure.box_mem_iff _ _).mp hv j
    exact (centered n (z := u j) (by omega)).symm.trans
      ((congrArg ZMod.valMinAbs h).trans (centered n (by omega)))
  funext j
  fin_cases j
  · exact eq 0 a hs.la (congrArg Prod.fst he)
  · exact eq 1 b hs.lb (congrArg (fun w => w.2.1) he)
  exact eq 2 d hs.ld (congrArg (fun w => w.2.2) he)

theorem far (hy : R ≤ separation (y-x)) : Far x y (High.box a b d) R := by
  intro z hz
  have h (n : ℕ+) (j : Fin 3) :
      (((z j : ZMod n.val).valMinAbs.natAbs : ℕ) : ℝ) ≤ dist 0 z := by
    refine (Nat.cast_le.mpr (reduce n (z j))).trans ?_
    rw [← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs,dist_zero_left,← Int.norm_eq_abs]
    exact norm_le_pi_norm z j
  rw [hz,Posterior.place,add_sub_cancel_left] at hy
  refine (Nat.cast_le.mpr hy).trans ?_
  rw [separation,Nat.cast_max,Nat.cast_max]
  exact max_le (h a 0) (max_le (h b 1) (h d 2))

theorem period (hs : Selected.Size P L a b d) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (ht : 2*r*m^4 ≤ min (separation (y-x)) (L.val/16)) :
    ∃ R k A, Family r R k A ∧ k ≤ m ∧ m < 2*k ∧ 3*R ≤ L.val ∧
      Set.InjOn (High.box a b d) (box (3*R) : Set Site) ∧ Far x y (High.box a b d) R := by
  obtain ⟨hy,hL⟩ := le_min_iff.mp ht
  have hp : 0 < 2*r := by omega
  obtain ⟨k,A,hf⟩ := Posterior.family hr (Nat.le_mul_of_pos_right (2*r)
    (pow_pos (by omega : 0 < m) 4))
  have hk : k ≤ m := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)) hp).not_ge
      hf.small
  have hk' : m < 2*k := by
    by_contra! h
    apply hf.large.not_ge
    calc
      32*r*k^4 = 2*r*(2*k)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have hL' := L.pos
  exact ⟨_,k,A,hf,hk,hk',by omega,chart hs (by omega),far hy⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Scatter
