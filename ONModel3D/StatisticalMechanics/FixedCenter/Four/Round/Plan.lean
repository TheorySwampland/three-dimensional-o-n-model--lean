module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Price
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Power

/-! Instantiate the nineteen scans and bound their cumulative effective
intensity using only entrance bounds up to the current visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Finset Scan

abbrev Index := Fin (18+1)

def plan (T : Type) [Fintype T] (u a : ℝ) : Plan T (18+1) where
  order := (Fintype.equivFin T).symm
  p j := (program a j).prob u
  lower j := (program a j).cut u
  byTwo j := (program a j).byTwo

variable {u a M h : ℝ}
namespace Band

variable (g : Band u a M h)
include g

theorem valid (T : Type) [Fintype T] : (plan T u a).Valid := by
  have b := shape g.range
  exact ⟨fun _ => Real.rpow_pos_of_pos g.pos _,
    fun i => (g.toTiny.prob_le (b.basic i)).trans (by norm_num),
    fun _ => Real.rpow_pos_of_pos g.pos _⟩

theorem intensity (d : Index → ℝ) (j : Index)
    (hd : ∀ i ≤ j, d i ≤ (program a i).freq u) :
    (∑ i ∈ Iic j, (program a i).prob u * Real.sqrt (d i)) ≤
      (program a j).info u := by
  have b := shape g.range
  refine le_trans ?_ (g.toTiny.intensity _)
  have hs (i : Index) (hi : i ∈ Iic j) :
      (program a i).prob u * Real.sqrt (d i) ≤ u ^ (program a j).e := by
    have he := mem_Iic.mp hi
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd i he))
      (Real.rpow_nonneg g.pos.le _)).trans ?_
    rw [Row.freq, g.toTiny.root, ← Real.rpow_add g.pos]
    exact g.toTiny.exp ((b.antitone (Fin.le_def.mp he)).trans (b.basic i).le)
  refine (sum_le_sum hs).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg g.pos.le _)
  have hc : #(Iic j) ≤ 19 := (card_le_univ _).trans (by simp [Index])
  exact_mod_cast hc

end Band

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
