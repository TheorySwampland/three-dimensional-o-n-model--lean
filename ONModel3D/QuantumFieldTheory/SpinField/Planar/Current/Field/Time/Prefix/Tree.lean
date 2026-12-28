module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Plan

/-! A signed comparison on the arrival tree. Only the two intermediate
balances must have finite total mass. This allows the last step to
carry a charge to be estimated after integrating over prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
  (a : I) (q : I → ℝ) {F H : Process I}

def visit (F : Process I) := ∑' u, Stop.node G a q F u

theorem visit_scale (c : ℝ≥0∞) (hf : adapted F) :
    visit G a q (fun u y r => c * F u y r) = c * visit G a q F := by
  rw [visit,visit,← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [Stop.node,Stop.node,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ =>
    arrival_const_mul G _ _ _ _ c ((hf u y).comp (measurable_pi_apply 0))

theorem visit_series {α : Type} [Countable α] {f : α → Process I} (hf : ∀ i, adapted (f i)) :
    visit G a q (fun u y r => ∑' i, f i u y r) = ∑' i, visit G a q (f i) := by
  unfold visit
  rw [tsum_comm (f := fun i u => Stop.node G a q (f i) u)]
  refine tsum_congr fun u => ?_
  unfold Stop.node
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun y _ =>
    arrival_tsum G _ _ _ _ (fun i => (hf i u y).comp (measurable_pi_apply 0))

theorem visit_add (hf : adapted F) (hh : adapted H) :
    visit G a q (fun u y r => F u y r + H u y r) = visit G a q F + visit G a q H := by
  let K (i : Bool) := if i then F else H
  have hk (i : Bool) : adapted (K i) := by cases i; exact hh; exact hf
  simpa only [tsum_fintype,Fintype.sum_bool,K,ite_true,Bool.false_eq_true,ite_false]
    using visit_series G a q hk

variable {q}

theorem visit_mono (hq : 0 ≤ q)
    (h : ∀ u y r, 0 ≤ r → r ≤ q → F u y r ≤ H u y r) :
    visit G a q F ≤ visit G a q H :=
  tsum_le_tsum fun u => Finset.sum_le_sum fun y _ =>
    arrival_mono G hq fun _ hr he _ => h u y _ hr he

variable (q)

theorem node_start (F : Process I) : Stop.node G a q F [] = F [] a q := by
  rw [Stop.node,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [arrival,List.nil_append,List.head?_cons,ite_true,List.tail_cons,run_nil,initial]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (vacuum_pos G q)).ne'
      ENNReal.ofReal_ne_top
  intro y _ hy
  simp [arrival,hy]

theorem node_step (hf : adapted F) (u : List I) :
    Stop.node G a q (advance G F) u =
      ∑ y, Stop.node G a q F (u ++ [y]) := by
  unfold Stop.node
  refine Finset.sum_congr rfl fun y _ => ?_
  let K (j : I) (s : History I) :=
    arrival G (s 0) y j [y] (fun t => F (u ++ [y]) j (t 0))
  have hk (j : I) : Measurable (K j) :=
    (Choose.arrival_measurable G _ _ _ (hf _ _)).comp (measurable_pi_apply 0)
  exact (arrival_sum G Finset.univ q a y u hk).trans
    (Finset.sum_congr rfl fun j _ => (Choose.arrival_join G q a j y u [] _).symm)

omit [Fintype E] [DecidableEq I] in
private theorem snoc (f : List I → ℝ≥0∞) :
    (∑' u, f u) = f [] + ∑' u, ∑ y, f (u ++ [y]) := by
  let e := (show Function.Involutive (List.reverse (α := I)) from List.reverse_reverse).toPerm _
  have hr (H : List I → ℝ≥0∞) : (∑' u : List I, H u.reverse) = ∑' u, H u := e.tsum_eq _
  rw [← hr f,tsum_list]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [List.reverse_cons]
  exact hr (fun u => f (u ++ [y]))

theorem visit_step (hf : adapted F) :
    visit G a q F = F [] a q + visit G a q (advance G F) := by
  rw [visit,snoc,node_start,visit]
  exact congrArg (_ + ·) (tsum_congr fun u => (node_step G a q hf u).symm)

theorem transfer (hq : 0 ≤ q) {U V D R : Process I} (hd : adapted D) (hr : adapted R)
    (hu : adapted U) (hv : adapted V)
    (h₁ : visit G a q U ≠ ⊤) (h₂ : visit G a q V ≠ ⊤)
    (h : ∀ u y r, 0 ≤ r → r ≤ q →
      D u y r + U u y r + advance G V u y r ≤
        R u y r + V u y r + advance G U u y r) :
    visit G a q D ≤ V [] a q + visit G a q R := by
  have hdu : adapted (fun u y r => D u y r + U u y r) :=
    fun u y => (hd u y).add (hu u y)
  have hrv : adapted (fun u y r => R u y r + V u y r) :=
    fun u y => (hr u y).add (hv u y)
  have ht := visit_mono G a hq
    (F := fun u y r => D u y r + U u y r + advance G V u y r)
    (H := fun u y r => R u y r + V u y r + advance G U u y r) h
  rw [visit_add G a q hdu (advance_adapted G hv),visit_add G a q hrv
    (advance_adapted G hu),visit_add G a q hd hu,visit_add G a q hr hv,
    visit_step G a q hv] at ht
  have hb : visit G a q (advance G U) ≤ visit G a q U :=
    (le_add_self).trans_eq (visit_step G a q hu).symm
  have h₂' : visit G a q (advance G V) ≠ ⊤ := by
    rw [visit_step G a q hv] at h₂
    exact (ENNReal.add_ne_top.mp h₂).2
  apply ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.mpr ⟨h₁,h₂'⟩)
  rw [← add_assoc]
  exact ht.trans ((add_le_add le_rfl hb).trans_eq (by ac_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
