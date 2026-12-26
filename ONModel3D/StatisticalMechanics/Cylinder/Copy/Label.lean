module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic

/-! The half-open frequency convention picks one label per residue.
Reflection of the least absolute residue puts the tie at the left endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

abbrev Label (L : ℕ+) := {k : Momentum // Admissible L (some k)}

def reduce (L : ℕ+) (k : Momentum) : Square L := fun i => k i

variable {L : ℕ+}

def rep (j : Square L) : Momentum := fun i => -(-j i).valMinAbs

theorem admissible_rep (j : Square L) : Admissible L (some (rep j)) := by
  intro k h i
  cases h
  have h₁ := (ZMod.valMinAbs_mem_Ioc (-j i)).1
  have h₂ := (ZMod.valMinAbs_mem_Ioc (-j i)).2
  change -(L.val : ℤ) ≤ 2 * -(-j i).valMinAbs ∧ 2 * -(-j i).valMinAbs < L.val
  omega

theorem reduce_rep (j : Square L) : reduce L (rep j) = j := by
  funext i
  simp [reduce,rep]

theorem rep_reduce {k : Momentum} (h : Admissible L (some k)) : rep (reduce L k) = k := by
  funext i
  have h₁ := (h k rfl i).1
  have h₂ := (h k rfl i).2
  apply neg_eq_iff_eq_neg.mpr
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨(Int.cast_neg _).symm,by
    rw [Set.mem_Ioc]
    omega⟩

theorem reduce_inj {k k' : Momentum} (h : Admissible L (some k))
    (h' : Admissible L (some k')) : reduce L k = reduce L k' ↔ k = k' :=
  ⟨fun he => by simpa only [rep_reduce h,rep_reduce h'] using congrArg rep he,
    congrArg (reduce L)⟩

def labelEquiv (L : ℕ+) : Square L ≃ Label L where
  toFun j := ⟨rep j,admissible_rep j⟩
  invFun k := reduce L k.val
  left_inv := reduce_rep
  right_inv k := Subtype.ext (rep_reduce k.property)

abbrev labelFintype (L : ℕ+) : Fintype (Label L) := Fintype.ofEquiv _ (labelEquiv L)

attribute [instance] labelFintype

theorem card_label (L : ℕ+) : Fintype.card (Label L) = L.val ^ 2 := by
  rw [← Fintype.card_congr (labelEquiv L)]
  simp [Square]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
