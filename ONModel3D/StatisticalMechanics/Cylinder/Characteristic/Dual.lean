module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Definition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The real-mode coefficients give all continuous linear tests on full readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

theorem pairing_comm (a x : Full N S) : pairing a x = pairing x a := by
  simp only [pairing, pair]
  rw [real_inner_comm a.1]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [real_inner_comm (a.2 i).1.1, real_inner_comm (a.2 i).1.2,
    real_inner_comm (a.2 i).2.1, real_inner_comm (a.2 i).2.2]

theorem pairing_add (a x y : Full N S) :
    pairing a (x+y) = pairing a x + pairing a y := by
  simp only [pairing, pair, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
    sum_add_distrib]
  abel

theorem pairing_smul (r : ℝ) (a x : Full N S) :
    pairing a (r • x) = r * pairing a x := by
  simp only [pairing, pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_right,
    mul_add, Finset.mul_sum]

def dual (N : ℕ+) (S : Finset Label) : Full N S →ₗ[ℝ] Full N S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ pairing
    (fun x y a => by rw [pairing_comm, pairing_add, pairing_comm a x, pairing_comm a y])
    (fun r x a => by rw [pairing_comm, pairing_smul, pairing_comm a x, smul_eq_mul])
    pairing_add pairing_smul

theorem pair_nonneg (x : Pair N) : 0 ≤ pair x x :=
  add_nonneg real_inner_self_nonneg real_inner_self_nonneg

theorem pair_zero {x : Pair N} (h : pair x x = 0) : x = 0 := by
  have ha := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg).mp h
  exact Prod.ext (inner_self_eq_zero.mp ha.1) (inner_self_eq_zero.mp ha.2)

theorem positive {a : Full N S} (h : pairing a a = 0) : a = 0 := by
  have hp (k : ↥S) (_ : k ∈ univ) : 0 ≤ pair (a.2 k).1 (a.2 k).1 + pair (a.2 k).2 (a.2 k).2 :=
    add_nonneg (pair_nonneg _) (pair_nonneg _)
  have ha := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg (sum_nonneg hp)).mp h
  refine Prod.ext (inner_self_eq_zero.mp ha.1) (funext fun k => ?_)
  have hk := (sum_eq_zero_iff_of_nonneg hp).mp ha.2 k (mem_univ k)
  have hm := (add_eq_zero_iff_of_nonneg (pair_nonneg _) (pair_nonneg _)).mp hk
  exact Prod.ext (pair_zero hm.1) (pair_zero hm.2)

theorem covers (f : Full N S →L[ℝ] ℝ) : ∃ c : Full N S, ∀ z, pairing c z = f z := by
  have hi : Function.Injective (dual N S) :=
    (injective_iff_map_eq_zero _).mpr fun a ha => positive (LinearMap.congr_fun ha a)
  have hs : Function.Surjective (dual N S) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_linearMap_self ℝ ℝ (Full N S)).symm).mp hi
  obtain ⟨c, hc⟩ := hs f.toLinearMap
  exact ⟨c, fun z => LinearMap.congr_fun hc z⟩

theorem continuous_pairing (c : Full N S) : Continuous (pairing c) :=
  (dual N S c).continuous_of_finiteDimensional

theorem continuous_test (c : Full N S) : Continuous (test c) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_pairing c)).mul
    continuous_const)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
