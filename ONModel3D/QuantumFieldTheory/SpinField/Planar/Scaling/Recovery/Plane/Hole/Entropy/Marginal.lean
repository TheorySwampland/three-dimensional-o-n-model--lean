module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Register
import Mathlib.Tactic.Ring

/-! Marginal sums of finite records and the logarithm of a conditional factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)
open scoped BigOperators Classical
variable {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {A Y Z D : Finset α}

theorem sum_weight_mul_restrict (h : A ⊆ D) (f : Pattern A → ℝ) :
    (∑ p : Pattern D, weight μ p * f (restrictBits h p)) =
      ∑ a : Pattern A, weight μ a * f a := by
  have hd : Disjoint A (D \ A) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hu : A ∪ D \ A = D := union_sdiff_of_subset h
  let e := split hd hu
  have he (a : Pattern A) (q : Pattern (D \ A)) : restrictBits h (e.symm (a,q)) = a :=
    congrArg Prod.fst (e.apply_symm_apply (a,q))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp_rw [he, show ∀ q, weight μ (e.symm (a,q)) = weight μ a * weight (PinnedLaw μ a) q
    from weight_split μ hd hu a]
  rw [← sum_mul, ← mul_sum, sum_weight, mul_one]

theorem sum_log_restrict (h : A ⊆ D) :
    (∑ p : Pattern D, weight μ p * Real.log (weight μ (restrictBits h p))) =
      -shannon μ A := by
  rw [sum_weight_mul_restrict μ h (fun p => Real.log (weight μ p)), shannon, neg_neg]

theorem sum_log_factor (hy : Y ⊆ D) (hz : Z ⊆ D) :
    (∑ p : Pattern D, weight μ p * Real.log (factor μ hy hz p)) =
      shannon μ Z - shannon μ (Y ∪ Z) := by
  calc
    _ = ∑ p : Pattern D, (weight μ p * Real.log (weight μ (restrictBits (union_subset hy hz) p)) -
        weight μ p * Real.log (weight μ (restrictBits hz p))) := by
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : weight μ p = 0
      · simp only [hp, zero_mul, sub_self]
      have h : 0 < weight μ p := lt_of_le_of_ne (weight_nonneg μ p) (Ne.symm hp)
      have h₁ := (h.trans_le (weight_restrict_le μ (union_subset hy hz) p)).ne'
      have h₂ := (h.trans_le (weight_restrict_le μ hz p)).ne'
      rw [factor_eq_div μ hy hz p h₂, Real.log_div h₁ h₂, mul_sub]
    _ = _ := by
      rw [sum_sub_distrib, sum_log_restrict μ (union_subset hy hz), sum_log_restrict μ hz]
      ring

/-- The one-hole reference law has total mass one. -/
theorem sum_single_reference (hy : Y ⊆ D) (hz : Z ⊆ D \ Y) :
    (∑ p : Pattern D, weight μ (rest Y p) * factor μ hy (hz.trans sdiff_subset) p) = 1 := by
  have hd : Disjoint (D \ Y) Y := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 hb
  have hu : D \ Y ∪ Y = D := sdiff_union_of_subset hy
  let e := split hd hu
  have he (a : Pattern (D \ Y)) (y : Pattern Y) :
      rest Y (e.symm (a,y)) = a := congrArg Prod.fst (e.apply_symm_apply (a,y))
  have hy' (a : Pattern (D \ Y)) (y : Pattern Y) :
      restrictBits hy (e.symm (a,y)) = y := congrArg Prod.snd (e.apply_symm_apply (a,y))
  have hz' (a : Pattern (D \ Y)) (y : Pattern Y) :
      restrictBits (hz.trans sdiff_subset) (e.symm (a,y)) = restrictBits hz a := by
    exact congrArg (restrictBits hz) (he a y)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  calc
    _ = ∑ a : Pattern (D \ Y), weight μ a := by
      refine sum_congr rfl fun a _ => ?_
      simp only [factor, he, hz', hy', ← mul_sum]
      let fY : Fintype (Pattern Y) := by
        letI : DecidableEq α := Classical.decEq α
        infer_instance
      have hnorm : (∑ y ∈ @univ (Pattern Y) fY, conditional μ (restrictBits hz a) y) = 1 :=
        sum_conditional μ (restrictBits hz a) Y
      calc
        _ = weight μ a * ∑ y ∈ @univ (Pattern Y) fY, conditional μ (restrictBits hz a) y := by
          apply congrArg (weight μ a * ·)
          refine sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [mem_univ]
        _ = _ := (congrArg (weight μ a * ·) hnorm).trans (mul_one _)
    _ = _ := sum_weight μ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy
end
