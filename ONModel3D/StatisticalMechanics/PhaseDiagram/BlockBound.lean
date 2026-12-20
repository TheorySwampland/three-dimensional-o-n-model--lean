module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockFourier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen

/-! Mean squared spin of a block versus the periodic zero mode. The
nonzero modes cost the Green energy of the normalized block indicator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

variable {B : Finset (DyadicTorus k)}

def blockRemainder (B : Finset (DyadicTorus k)) (j : Fin N) (η : Config N k) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (Frequency k)).erase 0,
    modeSquare j χ η * finiteTorusBlockCharacterWeight B χ

theorem blockRemainder_identity (hb : B.Nonempty) (η : Config N k) :
    (∑ j, blockRemainder B j η) =
      (Fintype.card (DyadicTorus k) : ℝ) *
        (∑ x, ‖blockMean B (torusShift x η)‖^2) -
      (Fintype.card (DyadicTorus k) : ℝ)^2 * ‖torusMean η‖ ^ 2 := by
  have he (j : Fin N) : blockRemainder B j η + modeSquare j 0 η =
      ∑ χ : Frequency k, modeSquare j χ η * finiteTorusBlockCharacterWeight B χ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Frequency k)),
      finiteTorusBlockCharacterWeight_zero,ite_eq_right (Finset.card_ne_zero.mpr hb),mul_one]
    rfl
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ)
    (fun j _ => he j)
  rw [Finset.sum_add_distrib,sum_modeSquare_zero,block_parseval] at hs
  exact eq_sub_of_add_eq hs

theorem integrable_blockRemainder (B : Finset (DyadicTorus k)) (j : Fin N)
    (ρ : ProbabilityMeasure (Config N k)) : Integrable (blockRemainder B j) ρ.toMeasure :=
  integrable_finsetSum _ fun χ _ => (integrable_modeSquare j χ ρ).mul_const _

theorem integral_blockRemainder (hb : B.Nonempty) {ρ : ProbabilityMeasure (Config N k)}
    (ht : StationaryPeriod ρ) :
    (∫ η, ∑ j, blockRemainder B j η ∂ρ.toMeasure) =
      (Fintype.card (DyadicTorus k) : ℝ)^2 *
      ((∫ η, ‖blockMean B η‖^2 ∂ρ.toMeasure) - ∫ η, ‖torusMean η‖^2 ∂ρ.toMeasure) := by
  have hc : Continuous (fun η : Config N k => ‖blockMean B η‖^2) :=
    (continuous_blockMean N B).norm.pow 2
  have hi (x : DyadicTorus k) :
      Integrable (fun η => ‖blockMean B (torusShift x η)‖^2) ρ.toMeasure :=
    (hc.comp (continuous_torusShift N x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : Integrable (fun η => ‖torusMean η‖ ^ 2) ρ.toMeasure :=
    ((continuous_torusMean N (DyadicTorus k)).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [blockRemainder_identity hb]
  rw [integral_sub ((integrable_finsetSum _ fun x _ => hi x).const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun x _ => hi x)]
  simp only [ht.integral_shift _ hc, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

def blockGreen (B : Finset (DyadicTorus k)) : ℝ :=
  finiteTorusBlockDifferenceAverage (finiteTorusZeroModeGreen isingTorusCharacterDispersion) B

theorem blockRemainder_bound (hβ : 0 < β) (B : Finset (DyadicTorus k)) (j : Fin N) :
    (∫ η, blockRemainder B j η ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      (Fintype.card (DyadicTorus k) : ℝ)^2 * (blockGreen B / β) := by
  let n := (Fintype.card (DyadicTorus k) : ℝ)
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  unfold blockRemainder
  rw [integral_finsetSum _ (fun χ _ => (integrable_modeSquare j χ _).mul_const _),
    blockGreen,finiteTorusBlockDifferenceAverage_zeroModeGreen,← mul_div_assoc,
    ← mul_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro χ hχ
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (modeSquare_bound hβ j χ (Finset.mem_erase.mp hχ).1)
    (finiteTorusBlockCharacterWeight_nonneg _ _)).trans_eq ?_
  change n / (β * _) * _ = n ^ 2 * (1 / n) * _ / β
  field_simp

theorem blockMean_bound (hβ : 0 < β) (hb : B.Nonempty) (N : ℕ+) :
    (∫ η, ‖blockMean B η‖^2 ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      (∫ η, ‖torusMean η‖^2 ∂(torusLaw N β (dyadicProjection k)).toMeasure) +
        (N : ℝ) * (blockGreen B / β) := by
  let n := (Fintype.card (DyadicTorus k) : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => blockRemainder_bound hβ B (j : Fin N))
  rw [← integral_finsetSum _ (fun j _ => integrable_blockRemainder B j _),
    integral_blockRemainder hb (stationary_torusLaw _ _ _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_left_comm (N : ℝ)] at h
  exact sub_le_iff_le_add'.mp ((mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp h)

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
