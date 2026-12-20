module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Ordered amplitude errors in os/vector/patch.md, lines 20–35 and 45.
The sum of the coordinate bounds, with either sign of the test added,
is monotone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory
open scoped unitInterval

def balance (x : I) : ℝ := Real.sqrt (x : ℝ) - Real.sqrt (1 - (x : ℝ))

theorem continuous_balance : Continuous balance :=
  continuous_subtypeVal.sqrt.sub (continuous_const.sub continuous_subtypeVal).sqrt

theorem monotone_balance : Monotone balance := by
  intro x y h
  have h' : (x : ℝ) ≤ y := h
  exact sub_le_sub (Real.sqrt_le_sqrt h') (Real.sqrt_le_sqrt (sub_le_sub_left h' 1))

theorem abs_sqrt_add_abs_sqrt (x y : I) :
    |Real.sqrt (x:ℝ) - Real.sqrt (y:ℝ)| +
      |Real.sqrt (1-(x:ℝ)) - Real.sqrt (1-(y:ℝ))| = |balance x - balance y| := by
  have he (u v : I) (h : u ≤ v) :
      |Real.sqrt (u:ℝ) - Real.sqrt (v:ℝ)| +
        |Real.sqrt (1-(u:ℝ)) - Real.sqrt (1-(v:ℝ))| = |balance u - balance v| := by
    have h' : (u : ℝ) ≤ v := h
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt h')),
      abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_left h' 1))),
      abs_of_nonpos (sub_nonpos.mpr (monotone_balance h))]
    unfold balance
    ring
  rcases le_total x y with h | h
  · exact he x y h
  · rw [abs_sub_comm (Real.sqrt (x:ℝ)), abs_sub_comm (Real.sqrt (1-(x:ℝ))),
      abs_sub_comm (balance x)]
    exact he y x h

variable {ι : Type*} [Fintype ι]

private theorem monotone_of_coordinate (F : (ι → I) → ℝ)
    (h : ∀ i (x y : ι → I), (∀ j, j ≠ i → x j = y j) → x i ≤ y i → F x ≤ F y) :
    Monotone F := by
  classical
  intro x y hxy
  let z (S : Finset ι) (i : ι) := if i ∈ S then y i else x i
  have he (S : Finset ι) : F x ≤ F (z S) := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hi ih =>
      refine ih.trans (h i _ _ (fun j hj => ?_) ?_)
      · simp [z, hj]
      · simpa [z, hi] using hxy i
  simpa [z] using he Finset.univ

theorem abs_integral_sub_le (μ ν : Measure (ι → I)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (G : C(ι → I,ℝ))
    (hG : ∀ i (x y : ι → I), (∀ j, j ≠ i → x j = y j) →
      |G x - G y| ≤ c i * |balance (x i) - balance (y i)|)
    (h : ∀ F : C(ι → I,ℝ), Monotone F → (∫ x, F x ∂ν) ≤ ∫ x, F x ∂μ) :
    |(∫ x, G x ∂μ) - (∫ x, G x ∂ν)| ≤
      ∑ i, c i * ((∫ x, balance (x i) ∂μ) - ∫ x, balance (x i) ∂ν) := by
  classical
  let W : C(ι → I,ℝ) := ⟨fun x => ∑ i, c i * balance (x i),
    continuous_finsetSum _ fun i _ => (continuous_balance.comp (continuous_apply i)).const_mul _⟩
  have hw (i : ι) (x y : ι → I) (he : ∀ j, j ≠ i → x j = y j) (hi : x i ≤ y i) :
      |G x - G y| ≤ W y - W x := by
    have hdiff : W y - W x = c i * balance (y i) - c i * balance (x i) := by
      simp only [W, ContinuousMap.coe_mk, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single i (fun j _ hj => by rw [he j hj, sub_self])
        (fun hn => (hn (Finset.mem_univ _)).elim)
    rw [hdiff, ← abs_of_nonneg (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (monotone_balance hi) (hc i))),
      ← mul_sub, abs_mul, abs_of_nonneg (hc i), abs_sub_comm (balance (y i))]
    exact hG i x y he
  have hp := h (W + G) (monotone_of_coordinate _ fun i x y he hi => by
    simp only [ContinuousMap.add_apply]
    linarith only [(abs_sub_le_iff.mp (hw i x y he hi)).1])
  have hm := h (W - G) (monotone_of_coordinate _ fun i x y he hi => by
    simp only [ContinuousMap.sub_apply]
    linarith only [(abs_sub_le_iff.mp (hw i x y he hi)).2])
  have hi (ρ : Measure (ι → I)) [IsProbabilityMeasure ρ] (F : C(ι → I,ℝ)) :
      Integrable F ρ := F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (ρ : Measure (ι → I)) [IsProbabilityMeasure ρ] :
      (∫ x, W x ∂ρ) = ∑ i, c i * ∫ x, balance (x i) ∂ρ := by
    simp only [W, ContinuousMap.coe_mk]
    rw [integral_finsetSum _ (f := fun i (x : ι → I) => c i * balance (x i)) (fun i _ =>
      ((continuous_balance.comp (continuous_apply i)).const_mul (c i)).integrable_of_hasCompactSupport
        (.of_compactSpace _))]
    simp only [integral_const_mul]
  simp only [ContinuousMap.add_apply, integral_add (hi ν W) (hi ν G),
    integral_add (hi μ W) (hi μ G)] at hp
  simp only [ContinuousMap.sub_apply, integral_sub (hi ν W) (hi ν G),
    integral_sub (hi μ W) (hi μ G)] at hm
  simp only [mul_sub, Finset.sum_sub_distrib, ← hs]
  exact abs_sub_le_iff.mpr ⟨by linarith only [hm], by linarith only [hp]⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
