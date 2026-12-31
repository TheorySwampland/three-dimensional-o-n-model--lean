module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Split
import Mathlib.Tactic

/-! The antisymmetric part at a single sign is the linear coefficient
of that sign, after both appearances in the quadratic form have
been combined. Its diagonal term is sign-independent. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

omit [AddCommGroup T] in
theorem rest_eq (d : T → T → ℝ) (w : T → ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    rest d w i σ ε = (∑ j ∈ univ.erase i, 2 * d i j * val j σ ε) + w i := by
  rw [rest,total,← add_sum_erase _ _ (mem_univ i)]
  ring

omit [AddCommGroup T] in
theorem change_rest (d : T → T → ℝ) (w : T → ℝ) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :
    rest d w i σ (changeAt i ε) = rest d w i σ ε := by
  rw [rest_eq,rest_eq]
  exact congrArg (· + w i) (sum_congr rfl fun _ hj =>
    congrArg (_ * ·) (change_other (ne_of_mem_erase hj) σ ε))

omit [AddCommGroup T] in
private theorem erase_square (hd : Regular d w) (i : T) (x : T → ℝ) :
    (∑ l, ∑ j, d l j * (x l * x j)) =
      d i i * x i ^ 2 + x i * (∑ j ∈ univ.erase i, 2 * d i j * x j) +
      ∑ l ∈ univ.erase i, ∑ j ∈ univ.erase i, d l j * (x l * x j) := by
  have hu (l : T) : (∑ j, d l j * (x l * x j)) =
      d l i * (x l * x i) + ∑ j ∈ univ.erase i, d l j * (x l * x j) :=
    (add_sum_erase _ _ (mem_univ i)).symm
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp_rw [hu]
  rw [sum_add_distrib,← add_assoc]
  apply congrArg (· + _)
  rw [add_assoc,← sum_add_distrib,mul_sum]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun j _ => ?_)
  rw [hd.symm j i]
  ring

omit [AddCommGroup T] in
theorem reduced_eq (hd : Regular d w) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    reduced d w i σ ε =
      d i i * val i σ ε ^ 2 +
      (∑ l ∈ univ.erase i, ∑ j ∈ univ.erase i, d l j * (val l σ ε * val j σ ε)) +
      (∑ l ∈ univ.erase i, w l * val l σ ε) + visible d σ := by
  rw [reduced,sample_eq,erase_square hd i (fun j => val j σ ε),
    ← add_sum_erase _ (fun l => w l * val l σ ε) (mem_univ i),cross,rest_eq]
  simp only [val]
  ring

omit [AddCommGroup T] in
theorem change_reduced (hd : Regular d w) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    reduced d w i σ (changeAt i ε) = reduced d w i σ ε := by
  rw [reduced_eq hd,reduced_eq hd,change_val,neg_sq]
  refine congrArg (· + _) (congrArg₂ (· + ·) (congrArg (_ + ·)
    (sum_congr rfl fun l hl => sum_congr rfl fun j hj => ?_)) (sum_congr rfl fun j hj => ?_))
  · rw [change_other (ne_of_mem_erase hl),change_other (ne_of_mem_erase hj)]
  rw [change_other (ne_of_mem_erase hj)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
