module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Distance

/-! Counting least absolute residues around an arbitrary center. -/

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

def interval (n : ℕ+) (r : ℝ) :=
  Finset.univ.filter fun z : ZMod n.val => (z.valMinAbs.natAbs : ℝ) ≤ r

theorem interval_le (n : ℕ+) (hr : 0 ≤ r) :
    ((interval n r).card : ℝ) ≤ 2*r+1 := by
  have he : (interval n r).card ≤ (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).card := by
    refine Finset.card_le_card_of_injOn ZMod.valMinAbs ?_ ZMod.injective_valMinAbs.injOn
    intro z hz
    have ht := Nat.le_floor (Finset.mem_filter.mp hz).2
    exact Finset.mem_Icc.mpr (by omega)
  rw [Int.card_Icc] at he
  have hb : (interval n r).card ≤ 2*⌊r⌋₊ + 1 := by omega
  have hb' : ((interval n r).card : ℝ) ≤ 2*(⌊r⌋₊ : ℝ) + 1 := by exact_mod_cast hb
  linarith only [hb',Nat.floor_le hr]

theorem le_interval (n : ℕ+) (hr : 0 ≤ r) (hn : 2*r ≤ n.val) :
    r ≤ ((interval n r).card : ℝ) := by
  have ht : 2*⌊r⌋₊ ≤ n.val := by
    have hi : 2*(⌊r⌋₊ : ℝ) ≤ n.val := by linarith only [hn,Nat.floor_le hr]
    exact_mod_cast hi
  have hl (m : ℕ) (hm : m ∈ Finset.range (⌊r⌋₊+1)) : (m : ZMod n.val).valMinAbs = m :=
    ZMod.valMinAbs_natCast_of_le_half (by rw [Finset.mem_range] at hm; omega)
  have hc : (Finset.range (⌊r⌋₊+1)).card ≤ (interval n r).card := by
    refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ZMod n.val)) ?_ ?_
    · intro m hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [hl m hm,Int.natAbs_natCast]
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le hr)
    · intro i hi j hj he
      have ha := congrArg ZMod.valMinAbs he
      rw [hl i hi, hl j hj] at ha
      exact_mod_cast ha
  rw [Finset.card_range] at hc
  exact (Nat.lt_floor_add_one r).le.trans (by exact_mod_cast hc)

theorem card_disk (i : Torus L b d) (r : ℝ) :
    (disk r i).card = (interval L r).card * ((interval b r).card * (interval d r).card) := by
  rw [← Finset.card_product,← Finset.card_product]
  refine Finset.card_bij' (fun j _ => j-i) (fun z _ => z+i) ?_ ?_
    (fun j _ => sub_add_cancel _ _) (fun z _ => add_sub_cancel_right _ _)
  · intro j hj
    simpa [interval,Nat.cast_max,separation,gap,max_le_iff] using mem_disk.mp hj
  · intro z hz
    rw [mem_disk, gap,add_sub_cancel_right]
    simpa [interval,Nat.cast_max,separation,max_le_iff] using hz

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
