module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel

/-! Pointwise precision for the two-color interpolation, counting both copies at a repeated site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Finset

variable {K I : Type} [Fintype K] [DecidableEq I] {x : K → I} {b : K → ℝ}
    {M X : ℝ} {t : ℝ}

omit [Fintype K] in
theorem stage_sq (m : K → Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : K) :
    stage b m t k ^ 2 ≤ b k ^ 2 := by
  unfold stage
  split
  · rw [mul_pow, Real.sq_sqrt ht.1]
    exact mul_le_of_le_one_left (sq_nonneg _) ht.2
  exact le_rfl

omit [DecidableEq I] in
theorem panel_positive (x : K → I) (hb : ∀ k, 0 ≤ b k) (m : K → Bool) (t : ℝ)
    (u : K × Fin 2) : 0 ≤ (panel x b m t).amp u := by
  change 0 ≤ stage b m t u.1
  unfold stage
  split
  · exact mul_nonneg (Real.sqrt_nonneg _) (hb _)
  exact hb _

theorem panel_price_eq (m : K → Bool) (a : I) :
    (panel x b m t).price a = 2 * ∑ k ∈ univ.filter (fun k => x k = a), stage b m t k ^ 2 := by
  rw [Channel.price, sum_filter, Fintype.sum_prod_type, sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : x k = a <;> simp [panel, Channel.paired, h, two_mul]

theorem price_le (hn : Twice x) (hm : 0 ≤ M) (hx : 0 < X) (hb : ∀ k, b k ^ 2 ≤ M/X)
    (m : K → Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (a : I) :
    (panel x b m t).price a ≤ 4 * M / X := by
  rw [panel_price_eq]
  have hc : (#{k | x k = a} : ℝ) ≤ 2 := by exact_mod_cast hn a
  have hu : (∑ k ∈ univ.filter (fun k => x k = a), stage b m t k ^ 2) ≤ 2 * (M/X) := by
    refine (sum_le_card_nsmul _ _ (M/X) fun k _ => (stage_sq m ht k).trans (hb k)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable {Λ : Finset Site}

def sites (x : K → ↥Λ) (k : K) : Site := (x k).val

theorem twice_subtype {x : K → ↥Λ} (hn : Twice (sites x)) : Twice x := by
  intro a
  refine le_trans (card_le_card ?_) (hn a.val)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp hk).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
