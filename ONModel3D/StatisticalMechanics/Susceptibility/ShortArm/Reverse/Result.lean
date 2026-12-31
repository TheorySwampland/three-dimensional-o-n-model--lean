module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Component
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias
import Mathlib.Tactic

/-! Inserting the wall event leaves a pair with a wall site unchanged
in expectation. The spin product on that event has magnitude at most one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

open ExternalField (Profile)
open ExternalField.Decay (continuous_coord abs_coord_le)
open FixedCenter.Large.Window (mean_sum)
open LayerBridge.Capacity (mean_mono mean_neg)
open PhaseDiagram.Decay.Radial (rad)
open ShortArm.Flag (Bond axis bonds arm hit reach)
open LeeYang (mean)

variable {N : ℕ+} {a : Fin N} {β : ℝ} {r : ℕ} {w : Profile N}
    {K : Type} [Fintype K] {J : K → ↥(box r) → ℝ} {y : ↥(box r)}

theorem pair_eq (β : ℝ) (he : ∀ z, w z a = 0) (hs : ∀ k i, rad i.val < r → J k i = 0)
    (x : ↥(box r)) (hy : y ∈ Wire.face r) :
    Wire.pair (Wire.action β a (box r) w J) a x y =
      mean (Wire.action β a (box r) w J)
        (fun σ => reach β a r x.val σ * ((σ x).val a * (σ y).val a)) := by
  classical
  let H := Wire.action β a (box r) w J
  let P := fun σ : Pattern N (box r) => (σ x).val a * (σ y).val a
  let B := bonds (box r)
  let W := fun (A : Finset Bond) (σ : Pattern N (box r)) => Flag.weight β B (axis a σ) A
  let U := arm x.val (Wire.wall r)
  have hH : Continuous H := Auxiliary.wire_continuous β a (box r) w J
  have hP : Continuous P := (continuous_coord x a).mul (continuous_coord y a)
  have hW : ∀ A, Continuous (W A) := Flag.continuous_weight β a (box r)
  have h₁ : P = fun σ => ∑ A ∈ B.powerset, W A σ * P σ := by
    funext σ
    rw [← Finset.sum_mul,show ∑ A ∈ B.powerset, W A σ = 1 from Flag.weight_sum ..,one_mul]
  have h₂ : (fun σ => reach β a r x.val σ * P σ) =
      fun σ => ∑ A ∈ B.powerset, W A σ * U A * P σ := by
    funext σ
    exact Finset.sum_mul _ _ _
  change mean H P = mean H (fun σ => reach β a r x.val σ * P σ)
  rw [h₂]
  conv_lhs => rw [h₁]
  rw [mean_sum hH B.powerset (fun A σ => W A σ * P σ) (fun A => (hW A).mul hP),
    mean_sum hH B.powerset (fun A σ => W A σ * U A * P σ)
      (fun A => ((hW A).mul continuous_const).mul hP)]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : hit A x.val (Wire.wall r)
  · simp only [U,arm,ite_eq_left h,mul_one]
  simp only [U,arm,ite_eq_right h,mul_zero,zero_mul]
  exact (uncovered β he hs hy h).trans (by simp [mean])

theorem pair_le (hβ : 0 ≤ β) (he : ∀ z, w z a = 0)
    (hs : ∀ k i, rad i.val < r → J k i = 0) (x : ↥(box r)) (hy : y ∈ Wire.face r) :
    |Wire.pair (Wire.action β a (box r) w J) a x y| ≤
      mean (Wire.action β a (box r) w J) (reach β a r x.val) := by
  have hH := Auxiliary.wire_continuous β a (box r) w J
  have hr := Flag.continuous_reach β a r x.val
  have hp := hr.mul ((continuous_coord x a).mul (continuous_coord y a))
  have hb (σ : Pattern N (box r)) :
      |reach β a r x.val σ * ((σ x).val a * (σ y).val a)| ≤ reach β a r x.val σ := by
    have hn := Flag.reach_nonneg hβ a r x.val σ
    rw [abs_mul,abs_of_nonneg hn,abs_mul]
    exact mul_le_of_le_one_right hn
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le y a σ)).trans (abs_coord_le x a σ))
  rw [pair_eq β he hs x hy]
  refine abs_le.mpr ⟨?_,mean_mono hH hp hr (fun σ => (abs_le.mp (hb σ)).2)⟩
  rw [← mean_neg]
  exact mean_mono hH hr.neg hp (fun σ => (abs_le.mp (hb σ)).1)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse
