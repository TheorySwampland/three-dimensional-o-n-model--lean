module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Fourier

/-! The dimension-three nonzero-mode sum is bounded uniformly after
division by the number of sites. This uses the finite-lattice Green bound
at the singleton block and half-side momentum cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

def greenTrace (k : ℕ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (Frequency k)).erase 0, (isingTorusCharacterDispersion χ)⁻¹

theorem greenTrace_nonneg (k : ℕ) : 0 ≤ greenTrace k :=
  Finset.sum_nonneg fun χ hχ => (inv_pos.mpr
    (isingTorusCharacterDispersion_pos_of_ne_zero χ (Finset.mem_erase.mp hχ).1)).le

theorem singleton_green (k : ℕ) :
    finiteTorusBlockDifferenceAverage
      (finiteTorusZeroModeGreen (isingTorusCharacterDispersion (d := 3) (k := k))) {0} =
      1 / (Fintype.card (DyadicTorus k) : ℝ) * greenTrace k := by
  simp only [finiteTorusBlockDifferenceAverage,Finset.card_singleton,Nat.cast_one,one_pow,div_one,
    Finset.sum_singleton,sub_self,finiteTorusZeroModeGreen,AddChar.map_zero_eq_one,map_one,
    Complex.one_re,one_mul,one_div,greenTrace]

theorem exists_greenTrace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, greenTrace k ≤ (Fintype.card (DyadicTorus k) : ℝ) * C := by
  obtain ⟨C,hC,H⟩ := exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power
    (d := 3) (by decide)
  refine ⟨C+1,by positivity,fun k => ?_⟩
  let M : ℕ := 2^(k+1)
  have hm : 0 < M := by unfold M; positivity
  have hs : isingDyadicSide k = M * 2 := by rw [isingDyadicSide_eq,pow_succ]
  have hl := H k {0} (Finset.singleton_nonempty _) M hm (by rw [hs]; omega)
  rw [singleton_green,hs,Finset.card_singleton,Nat.cast_one,mul_one,
    show 3-2 = (1 : ℕ) from rfl,pow_one] at hl
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have h1 : C * ((M : ℝ) / ((M*2 : ℕ) : ℝ)) ≤ C := by
    refine mul_le_of_le_one_right hC.le ((div_le_one (by positivity)).mpr ?_)
    exact_mod_cast (by omega : M ≤ M*2)
  have h2 : ((M*2 : ℕ) : ℝ)^2 / (16 * ((M+1 : ℕ) : ℝ)^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    nlinarith [sq_nonneg ((M:ℝ)+1)]
  have hh := hl.trans (add_le_add h1 h2)
  rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at hh
  exact hh

theorem sum_modeSquare_bound (hβ : 0 < β) (j : Fin N) (k : ℕ) :
    (∫ η, ∑ χ ∈ (Finset.univ : Finset (Frequency k)).erase 0, modeSquare j χ η
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      ((Fintype.card (DyadicTorus k) : ℝ) / β) * greenTrace k := by
  rw [integral_finsetSum _ (fun χ _ => integrable_modeSquare j χ _),greenTrace,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  refine (modeSquare_bound hβ j χ (Finset.mem_erase.mp hχ).1).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
