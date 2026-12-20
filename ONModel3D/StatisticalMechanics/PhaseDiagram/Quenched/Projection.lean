module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Dyadic sample windows embed in all larger quotients. At equal
scales the projected cube is a complete set of torus sites. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Periodic (cube cube_card cube_nonempty)

variable {r k : ℕ}

theorem cube_subset_cube (h : r ≤ k) : cube r ⊆ cube k := by
  have hl : isingDyadicSide r ≤ isingDyadicSide k := by
    rw [isingDyadicSide_eq, isingDyadicSide_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 2)
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
  exact Finset.mem_Ico.mpr ⟨hi.1, hi.2.trans_le (Int.ofNat_le.mpr hl)⟩

theorem injOn_cube (h : r ≤ k) :
    Set.InjOn (dyadicProjection k) (cube r : Set Site) := by
  intro x hx y hy he
  funext i
  have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (cube_subset_cube h hx) i)
  have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (cube_subset_cube h hy) i)
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (2^(k+2))).mp (congrFun he i)
  refine (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_)).symm
  rw [isingDyadicSide_eq] at hi hj
  omega

theorem image_cube_card (h : r ≤ k) :
    ((cube r).image (dyadicProjection k)).card = isingDyadicSide r ^ 3 :=
  (Finset.card_image_of_injOn (injOn_cube h)).trans (cube_card r)

theorem image_cube_univ (k : ℕ) : (cube k).image (dyadicProjection k) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [image_cube_card le_rfl, isingDyadicSide_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem image_cube_nonempty (r k : ℕ) :
    ((cube r).image (dyadicProjection k)).Nonempty :=
  (cube_nonempty r).image _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
