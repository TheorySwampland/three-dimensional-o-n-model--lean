module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Replace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Adjoining a last stochastic symbol preserves every earlier switch by summing its conditional row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet.Sparse
open scoped Classical

variable {X A : Type} {S : Finset X} {i n : ℕ} {ε : ℝ}
    {U V : ℕ → X → ℝ}

def prolong (n : ℕ) (U : ℕ → X → ℝ) (p : X × A → ℝ) (i : ℕ) (x : X × A) : ℝ :=
  if i < n then U i x.1 else p x

theorem path_initial (hi : i ≤ n) (U : ℕ → X → ℝ) (p : X × A → ℝ) (x : X × A) :
    path (prolong n U p) i x = path U i x.1 :=
  prod_congr rfl fun _ hj => ite_eq_left ((mem_range.mp hj).trans_le hi)

theorem path_complete (U : ℕ → X → ℝ) (p : X × A → ℝ) (n : ℕ) (x : X × A) :
    path (prolong n U p) (n+1) x = path U n x.1 * p x := by
  rw [path,prod_range_succ]
  exact congrArg₂ (· * ·) (path_initial le_rfl U p x) (ite_eq_right (lt_irrefl n))

theorem suffix_complete (hi : i < n) (V : ℕ → X → ℝ) (q : X × A → ℝ) (x : X × A) :
    suffix (prolong n V q) (n+1) i x = suffix V n i x.1 * q x := by
  rw [suffix,prod_Ico_succ_top hi]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (ite_eq_right (lt_irrefl n))
  exact fun _ hj => ite_eq_left (mem_Ico.mp hj).2

variable [Fintype A]

theorem sum_last {q : X × A → ℝ} (hq : ∀ x ∈ S, ∑ a, q (x,a) = 1)
    {Y : Type} [DecidableEq Y] (key : X → Y) (y : Y) (f : X → ℝ) :
    (∑ z ∈ S ×ˢ (univ : Finset A) with key z.1 = y, f z.1 * q z) =
      ∑ x ∈ S with key x = y, f x := by
  rw [sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : key x = y
  · simp only [ite_eq_left h,← mul_sum,hq x hx,mul_one]
  simp only [ite_eq_right h,sum_const_zero]

theorem earlier_switch (hi : i < n) (hs : Switch S U V n i ε)
    (p q : X × A → ℝ) (hq : ∀ x ∈ S, ∑ a, q (x,a) = 1) :
    Switch (S ×ˢ (univ : Finset A)) (prolong n U p) (prolong n V q) (n+1) i ε := by
  obtain ⟨Y,inst,keys,key,cost,hkey,hcost,hrow,he⟩ := hs
  refine ⟨Y,inst,keys,fun z => key z.1,cost,fun z hz => hkey z.1 (mem_product.mp hz).1,
    fun z hz => ?_,fun y hy => ?_,he⟩
  · rw [path_initial hi.le,prolong,prolong,ite_eq_left hi,ite_eq_left hi]
    exact hcost _ (mem_product.mp hz).1
  simp_rw [suffix_complete hi]
  exact (sum_last hq key y (suffix V n i)).trans (hrow y hy)

theorem final_switch (U V : ℕ → X → ℝ) (p q : X × A → ℝ)
    (he : ∑ x ∈ S, path U n x * ∑ a, |p (x,a) - q (x,a)| ≤ ε) :
    Switch (S ×ˢ (univ : Finset A)) (prolong n U p) (prolong n V q) (n+1) n ε := by
  refine ⟨X × A,inferInstance,S ×ˢ univ,id,fun z => path U n z.1 * |p z-q z|,
    fun _ hx => hx,fun z _ => ?_,fun y hy => ?_,?_⟩
  · rw [path_initial le_rfl,prolong,prolong,ite_eq_right (lt_irrefl n),
      ite_eq_right (lt_irrefl n)]
    rfl
  · have h : (S ×ˢ (univ : Finset A)).filter (fun z => id z = y) = {y} := by
      ext z
      simp only [mem_filter,id_eq,mem_singleton]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hy,he⟩⟩
    rw [h,sum_singleton]
    simp [suffix]
  rw [sum_product]
  simp only [← mul_sum]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
