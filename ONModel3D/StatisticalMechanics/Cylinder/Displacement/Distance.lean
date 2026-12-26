module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Cut

/-! Periodic supremum distance on the three-coordinate torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open High
open Direction (north)
open Stiffness.Mark (along vectors signMean spinAction)
open Filter
open scoped InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h : ℝ}

variable {a r : ℝ}

variable {i j k : Torus L b d}

def gap (i j : Torus L b d) := (separation (j-i) : ℝ)

theorem separation_zero (L b d : ℕ+) : separation (0 : Torus L b d) = 0 := by
  simp [separation]

theorem separation_neg (i : Torus L b d) : separation (-i) = separation i := by
  simp only [separation,Prod.fst_neg,Prod.snd_neg,ZMod.natAbs_valMinAbs_neg]

theorem separation_add (i j : Torus L b d) : separation (i+j) ≤ separation i + separation j := by
  simp only [separation,Prod.fst_add,Prod.snd_add]
  have h₁ := ZMod.natAbs_valMinAbs_add_le i.1 j.1
  have h₂ := ZMod.natAbs_valMinAbs_add_le i.2.1 j.2.1
  have h₃ := ZMod.natAbs_valMinAbs_add_le i.2.2 j.2.2
  refine max_le ?_ (max_le ?_ ?_)
  · exact (h₁.trans (Int.natAbs_add_le _ _)).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (h₂.trans (Int.natAbs_add_le _ _)).trans (Nat.add_le_add
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h₃.trans (Int.natAbs_add_le _ _)).trans (Nat.add_le_add
      ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))

theorem gap_nonneg (i j : Torus L b d) : 0 ≤ gap i j := Nat.cast_nonneg _

theorem gap_self (i : Torus L b d) : gap i i = 0 := by
  rw [gap,sub_self,separation_zero,Nat.cast_zero]

theorem gap_comm (i j : Torus L b d) : gap i j = gap j i := by
  rw [gap,gap,← neg_sub,separation_neg]

theorem gap_triangle (i j k : Torus L b d) : gap i k ≤ gap i j + gap j k := by
  rw [gap,gap,gap,← Nat.cast_add]
  exact Nat.cast_le.mpr (by
    simpa only [sub_add_sub_cancel'] using separation_add (j-i) (k-j))

theorem gap_add (i j k : Torus L b d) : gap (i+k) (j+k) = gap i j := by
  rw [gap,gap,add_sub_add_right_eq_sub]

theorem mem_disk : j ∈ disk r i ↔ gap i j ≤ r := by
  simp [disk,gap]

theorem self_mem_disk (hr : 0 ≤ r) (i : Torus L b d) : i ∈ disk r i :=
  mem_disk.mpr ((gap_self i).trans_le hr)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
