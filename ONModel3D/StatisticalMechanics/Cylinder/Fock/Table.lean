module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Count
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Compression
import Mathlib.Tactic

/-! The occupation table in transverse components parametrizes symmetric tensor coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Table (I : Type) [Fintype I] (a : Occupation) :=
  ∀ k : ↥a.support, Count I (a k.val)

def tabulate (i : Slot a → I) : Table I a := fun k => tally fun t => i ⟨k,t⟩

theorem tabulate_surjective (I : Type) [Fintype I] [DecidableEq I] (a : Occupation) :
    Function.Surjective (tabulate (I := I) (a := a)) := by
  intro c
  choose u hu using fun k : ↥a.support => tally_surjective I (a k.val) (c k)
  exact ⟨fun t => u t.1 t.2, funext hu⟩

theorem tabulate_qty (i : Slot a → I) (k : ↥a.support) (r : I) :
    (tabulate i k).qty r = ∑ t : Slot a, if t.1 = k ∧ i t = r then 1 else 0 := by
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [tabulate, tally_eq, true_and]
  · intro l _ hl
    simp [hl]

theorem tabulate_permute (i : Slot a → I) (π : Equiv.Perm (Slot a))
    (hπ : ∀ t, (π t).1 = t.1) : tabulate (i ∘ π) = tabulate i := by
  refine funext fun k => Count.ext fun r => ?_
  rw [tabulate_qty, tabulate_qty]
  exact Fintype.sum_equiv π _ _ fun t => by rw [hπ, Function.comp_apply]

theorem tabulate_weight (z : I → ℂ) (i : Slot a → I) :
    (∏ t, z (i t)) = ∏ k : ↥a.support, ∏ r, z r ^ (tabulate i k).qty r := by
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun k _ => tally_weight z (fun t => i ⟨k,t⟩)

theorem profile_embed (i : Slot a → Axis N) (k : ↥a.support) (r : Axis N) :
    (Restriction.profile (embed i) k r.val).val = (tabulate i k).qty r := by
  simp only [Restriction.profile, embed, tabulate, tally, Subtype.val_inj]

theorem profile_axis (i : Slot a → Axis N) (k : ↥a.support) :
    (Restriction.profile (embed i) k 0).val = 0 := by
  have h (t : Fin (a k.val)) : embed i ⟨k,t⟩ ≠ 0 := (i ⟨k,t⟩).property.ne'
  simp [Restriction.profile, h]

/-- The original slot-permutation criterion now gives exact equality of coefficients. -/
theorem tabulate_same (v : symmetric (Axis N) a) {i j : Slot a → Axis N}
    (h : tabulate i = tabulate j) : v.val i = v.val j := by
  have he : Restriction.profile (embed i) = Restriction.profile (embed j) := by
    refine funext fun k => funext fun r => Fin.ext ?_
    by_cases hr : r = 0
    · rw [hr, profile_axis, profile_axis]
    let s : Axis N := ⟨r, Fin.pos_iff_ne_zero.mpr hr⟩
    exact (profile_embed i k s).trans (by rw [h, profile_embed j k s])
  obtain ⟨π,hπ,hij⟩ := Restriction.permute he
  have hj : j ∘ π = i := embed_injective hij
  rw [← hj, symmetric_apply v π hπ]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
