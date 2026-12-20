module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Green

/-! A vanishing Green bound for dyadic blocks, uniform in the larger torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

def cube (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) (isingDyadicSide r)

theorem cube_card (r : ℕ) : (cube r).card = isingDyadicSide r ^ 3 := by
  simp only [cube,Fintype.card_piFinset,Int.card_Ico,sub_zero,Int.toNat_natCast,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem cube_nonempty (r : ℕ) : (cube r).Nonempty :=
  Finset.card_pos.mp (by rw [cube_card]; exact pow_pos (isingDyadicSide_pos _) _)

theorem dyadic_side_factor {r k : ℕ} (h : r ≤ k) :
    isingDyadicSide k = 2^(k-r) * isingDyadicSide r := by
  rw [isingDyadicSide_eq,isingDyadicSide_eq,← pow_add,show k-r+(r+2) = k+2 by omega]

theorem exists_blockGreen_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r k : ℕ, r ≤ k → ∀ B : Finset (DyadicTorus k),
      B.card = isingDyadicSide r ^ 3 →
      finiteTorusBlockDifferenceAverage
        (finiteTorusZeroModeGreen isingTorusCharacterDispersion) B ≤ C / isingDyadicSide r := by
  obtain ⟨C,hC,H⟩ := exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power
    (d := 3) (by decide)
  refine ⟨C+1,by positivity,?_⟩
  intro r k hr B hb
  let m := isingDyadicSide r
  let M := 2^(k-r)
  have hm : 0 < m := isingDyadicSide_pos _
  have hm' : 2 ≤ m := by
    rw [show m = 2^(r+2) from rfl, pow_succ]
    have : 0 < 2^(r+1) := by positivity
    omega
  have hM : 0 < M := by unfold M; positivity
  have hs : isingDyadicSide k = M * m := dyadic_side_factor hr
  have hn : B.Nonempty := Finset.card_pos.mp (hb.symm ▸ pow_pos hm _)
  have hd : M ≤ isingDyadicSide k / 2 := by
    rw [hs, Nat.le_div_iff_mul_le (by decide)]
    exact Nat.mul_le_mul_left M hm'
  refine (H k B hn M hM hd).trans ?_
  rw [hs,hb,show (3:ℕ)-2 = 1 from rfl,pow_one,add_div]
  apply add_le_add
  · push_cast
    exact le_of_eq (by field_simp; rfl)
  · change _ ≤ 1 / (m : ℝ)
    change ((M * m : ℕ) : ℝ)^2 / (16 * ((M+1 : ℕ) : ℝ)^2 * ((m^3 : ℕ) : ℝ)) ≤ _
    push_cast
    field_simp
    nlinarith [sq_nonneg (M:ℝ),Nat.cast_nonneg (α := ℝ) M]

theorem tendsto_inv_side : Tendsto (fun r => (isingDyadicSide r : ℝ)⁻¹) atTop (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (f := id) (fun n => (show n ≤ n+2 by omega).trans
    (Nat.lt_two_pow_self (n := n+2)).le) tendsto_id

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
