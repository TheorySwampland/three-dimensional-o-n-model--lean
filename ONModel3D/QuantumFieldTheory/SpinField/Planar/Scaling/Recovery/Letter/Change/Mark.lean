module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mean

/-! Stability of the local exploration score at one realized word.
The cost is uniform over every choice of pinned tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Posterior
open Gap.Report (Test)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Block (tile width center ball region pinsets pinCost mark localGap)
local notation "Ω" => SpinConfiguration 2

variable (c : Site) (L : ℕ) (v : Site) {I : Type} [Fintype I]
    {S T : I × Fin 2 → Observable}
    (hS : ∀ i, Measurable (S i)) (hT : ∀ i, Measurable (T i))

private theorem gap_le (J : Finset Site) (σ : Ω) :
    localGap c L S hS 0 v J σ ≤ localGap c L T hT 0 v J σ +
      (after c L v J S T σ + before c L v J S T σ) := by
  let A := tile c L v
  let U := updateLaw betaChi (ball c L v 3 \ region c L J) σ
  let V := Block.referencePrior c L v J σ
  let a := image U S 0 (read A)
  let b := image U T 0 (read A)
  let d := image V T 0 (read A)
  let e := image V S 0 (read A)
  have : IsProbabilityMeasure b := image_probability U hT 0 (continuous_read _).measurable
  have : IsProbabilityMeasure d := image_probability V hT 0 (continuous_read _).measurable
  change tvDist a e ≤ tvDist b d + (tvDist a b + tvDist e d)
  rw [tvDist_comm e d]
  linarith only [tvDist_triangle a b e,tvDist_triangle b d e]

private theorem mark_le (σ : Ω) :
    mark c L S hS 0 v σ ≤ mark c L T hT 0 v σ +
      (∑ J ∈ pinsets v, (after c L v J S T σ + before c L v J S T σ)) / 2 := by
  have h := Finset.sum_le_sum (s := pinsets v) fun J _ => gap_le c L v hS hT J σ
  rw [Finset.sum_add_distrib] at h
  have hn : 0 ≤ ∑ J ∈ pinsets v, (after c L v J S T σ + before c L v J S T σ) :=
    Finset.sum_nonneg fun _ _ => add_nonneg tvDist_nonneg tvDist_nonneg
  unfold mark
  rw [← min_add_add_right]
  exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (div_nonneg hn zero_le_two)))
    ((min_le_right _ _).trans (by linarith only [h]))

def factor : ℝ := 1 + 2 * pinCost

theorem factor_pos : 0 < factor := add_pos one_pos (mul_pos two_pos Block.pinCost_pos)

theorem mark_change (hs : ∀ i, Block.Local L (S i)) (ht : ∀ i, Block.Local L (T i)) :
    (∫ σ, likelihood S 0 σ * mark c L S hS 0 v σ ∂(free c L v).toMeasure) ≤
      (∫ σ, likelihood T 0 σ * mark c L T hT 0 v σ ∂(free c L v).toMeasure) +
      factor * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂(free c L v).toMeasure := by
  let μ := (free c L v).toMeasure
  let G (J : Finset Site) (σ : Ω) := likelihood S 0 σ * after c L v J S T σ +
    likelihood S 0 σ * before c L v J S T σ
  have hG (J : Finset Site) (_ : J ∈ pinsets v) : Integrable (G J) μ :=
    (((weight_test hS).mul (after_test c L v J hS hT)).integrable μ).add
      (((weight_test hS).mul (before_test c L v J hS hT)).integrable μ)
  have hi := ((weight_test hS).mul (Block.mark_test c L S hS 0 v)).integrable μ
  have hj := ((weight_test hT).mul (Block.mark_test c L T hT 0 v)).integrable μ
  have hd : Integrable (fun σ => |likelihood S 0 σ - likelihood T 0 σ|) μ :=
    (((weight_test hS).integrable μ).sub ((weight_test hT).integrable μ)).abs
  let E := ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂μ
  have hE : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
  have hsum : (∑ J ∈ pinsets v, ∫ σ, G J σ ∂μ) ≤ pinCost * (4 * E) := by
    refine (Finset.sum_le_card_nsmul _ _ (4 * E) ?_).trans ?_
    · intro J hJ
      unfold G
      rw [integral_add (((weight_test hS).mul (after_test c L v J hS hT)).integrable μ)
        (((weight_test hS).mul (before_test c L v J hS hT)).integrable μ)]
      exact (add_le_add (after_le c L v J hS hT hs ht hJ)
        (before_le c L v J hS hT)).trans_eq (show 2 * E + 2 * E = 4 * E by ring)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Block.pinsets_card v) (by positivity)
  refine (integral_mono hi (hj.add (hd.add ((integrable_finsetSum _ hG).div_const 2))) ?_).trans ?_
  · intro σ
    change _ ≤ likelihood T 0 σ * mark c L T hT 0 v σ +
      (|likelihood S 0 σ - likelihood T 0 σ| + (∑ J ∈ pinsets v, G J σ) / 2)
    refine (mul_le_mul_of_nonneg_left (mark_le c L v hS hT σ) (likelihood_pos S 0 σ).le).trans ?_
    rw [mul_add,mul_div_assoc',Finset.mul_sum,← add_assoc]
    refine add_le_add ?_ (le_of_eq (congrArg (· / 2) (Finset.sum_congr rfl fun J _ => mul_add ..)))
    rw [← sub_le_iff_le_add',← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((Block.mark_test c L T hT 0 v).2 σ))
  rw [integral_add' hj (hd.add ((integrable_finsetSum _ hG).div_const 2)),
    integral_add' hd ((integrable_finsetSum _ hG).div_const 2),integral_div,
    integral_finsetSum _ hG]
  refine add_le_add le_rfl ?_
  change E + (∑ J ∈ pinsets v, ∫ σ, G J σ ∂μ) / 2 ≤ factor * E
  unfold factor
  linarith only [hsum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change
end
