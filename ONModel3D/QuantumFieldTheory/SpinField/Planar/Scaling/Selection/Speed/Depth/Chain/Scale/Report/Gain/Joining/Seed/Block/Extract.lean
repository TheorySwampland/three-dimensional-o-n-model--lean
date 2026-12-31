module

public import UniqueCFT.Lattice.Report.Law
import Mathlib.Tactic.Ring

/-! Integrate the unused independent letters while one embedded word
is kept exact, including its weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A] (e : I ↪ J)
    (P : J → Law A) (W : J → A → ℝ) (x : I → A)

def outside (e : I ↪ J) : Finset J := univ \ univ.image e

def fixed (j : J) (a : A) := if ∀ i, e i = j → a = x i then W j a else 0

omit [Fintype A] in
theorem fixed_eq (y : J → A) : (∏ j, fixed e W x j (y j)) =
    if y ∘ e = x then ∏ j, W j (y j) else 0 := by
  by_cases h : y ∘ e = x
  · rw [ite_eq_left h]
    refine prod_congr rfl fun j _ => ite_eq_left ?_
    rintro i rfl
    exact congrFun h i
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ (e i)) (ite_eq_right fun z => hi (z i rfl))

omit [Fintype J] in
theorem one (i : I) : (P (e i)).mean (fixed e W x (e i)) =
    W (e i) (x i) * (P (e i)).mass (x i) := by
  have he (a : A) : (∀ j, e j = e i → a = x j) ↔ a = x i :=
    ⟨fun h => h i rfl,fun h j hj => by rwa [e.injective hj]⟩
  simp only [Law.mean,fixed,he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact mul_comm _ _

theorem mean :
    (Law.array P).mean (fun y => if y ∘ e = x then ∏ j, W j (y j) else 0) =
      (∏ j ∈ outside e, (P j).mean (W j)) *
        (∏ i, W (e i) (x i)) * ∏ i, (P (e i)).mass (x i) := by
  simp_rw [← fixed_eq]
  rw [Law.array_factor,← prod_sdiff (subset_univ (univ.image e)),
    prod_image e.injective.injOn,mul_assoc,← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_)
    (prod_congr rfl fun i _ => one e P W x i)
  apply congrArg (P j).mean
  refine funext fun a => ite_eq_left fun i hi => ?_
  exact ((mem_sdiff.mp hj).2 (mem_image.mpr ⟨i,mem_univ _,hi⟩)).elim

theorem scaled (c a : ℝ) :
    (Law.array P).mean (fun y =>
      (∏ j, W j (y j)) / c * (if y ∘ e = x then a else 0)) =
      ((∏ j ∈ outside e, (P j).mean (W j))/c) *
        (∏ i, W (e i) (x i)) * (∏ i, (P (e i)).mass (x i)) * a := by
  have he (y : J → A) : (∏ j, W j (y j)) / c * (if y ∘ e = x then a else 0) =
      (a/c)*(if y ∘ e = x then ∏ j, W j (y j) else 0) := by
    split <;> ring
  simp_rw [he]
  rw [Law.mean_const_mul,mean]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Extract
end
