module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeCompare

/-! Merge one pair of labels at a time, as in the circular expansion
following os/angular.md (2). A signed coefficient may be replaced by
any pointwise nonnegative majorant in the first step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (axisSum)
open scoped ComplexOrder

variable {N : ℕ+} {T I : Type} [Fintype T] [AddCommGroup T]
  [Fintype I] [DecidableEq I] {i j : Fin N} {β : ℝ}

theorem torus_merge (h : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T)
    (l : I → Fin N) (c C : I → T → ℝ) (hc : ∀ a x, |c a x| ≤ C a x) :
    |∫ η, ∏ a, axisSum (l a) (c a) η ∂(torusLaw N β π).toMeasure| ≤
      ∫ η, ∏ a, axisSum (if l a = j then i else l a) (C a) η ∂(torusLaw N β π).toMeasure := by
  let P (a : I) (u : T × Bool) (η : T → Spin N) := leg i j (l a) u.2 (η u.1)
  have ht (a u) : Term h (P a u) := leg_term h _ _ _
  have hp (u : I → T × Bool) :
      0 ≤ ∫ η, ∏ a, P a (u a) η ∂(torusLaw N β π).toMeasure :=
    (Series.prod Finset.univ (fun a => P a (u a)) fun a _ => (ht a _).series).torus_nonneg hb π
  refine integral_majorant _ P (fun a u => (ht a u).cont) hp
    (fun a u => (↑(c a u.1 / 2) : ℂ) * phase j (l a) u.2)
    (fun a u => C a u.1 / 2) ?_ _ _ (fun a => axis_expansion i j (l a) (c a))
      (fun a => axis_merged i j (l a) (C a))
  intro a u
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (hc _ _) (by norm_num)

private theorem merge_subset (hb : 0 ≤ β) (π : Site →+ T) (l : I → Fin N)
    (C : I → T → ℝ) (hc : ∀ a x, 0 ≤ C a x) (i : Fin N) (S : Finset (Fin N)) :
    |∫ η, ∏ a, axisSum (l a) (C a) η ∂(torusLaw N β π).toMeasure| ≤
      |∫ η, ∏ a, axisSum (if l a ∈ S then i else l a) (C a) η ∂(torusLaw N β π).toMeasure| := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S _ ih =>
    by_cases h : i = k
    · subst k
      have he (a : I) : (if l a ∈ insert i S then i else l a) =
          (if l a ∈ S then i else l a) := by
        by_cases ha : l a = i <;> simp [Finset.mem_insert,ha]
      simp only [he]
      exact ih
    have he (a : I) : (if (if l a ∈ S then i else l a) = k then i else
        (if l a ∈ S then i else l a)) = (if l a ∈ insert k S then i else l a) := by
      by_cases ha : l a ∈ S <;> simp [Finset.mem_insert,ha,h]
    have ht := torus_merge h hb π (fun a => if l a ∈ S then i else l a) C C
      (fun a x => (abs_of_nonneg (hc a x)).le)
    simp only [he] at ht
    exact ih.trans (ht.trans (le_abs_self _))

theorem torus_axis_nonneg (h : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T)
    (C : I → T → ℝ) (hc : ∀ a x, 0 ≤ C a x) :
    0 ≤ ∫ η, ∏ a, axisSum i (C a) η ∂(torusLaw N β π).toMeasure := by
  have ht := torus_merge h hb π (fun _ => i) C C (fun a x => (abs_of_nonneg (hc a x)).le)
  simpa only [ite_self] using (abs_nonneg _).trans ht

theorem torus_mixed_le_axis (h : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T)
    (l : I → Fin N) (c C : I → T → ℝ) (hc : ∀ a x, |c a x| ≤ C a x) :
    |∫ η, ∏ a, axisSum (l a) (c a) η ∂(torusLaw N β π).toMeasure| ≤
      ∫ η, ∏ a, axisSum i (C a) η ∂(torusLaw N β π).toMeasure := by
  have hC : ∀ a x, 0 ≤ C a x := fun a x => (abs_nonneg _).trans (hc a x)
  refine (torus_merge h hb π l c C hc).trans ((le_abs_self _).trans ?_)
  have ht := merge_subset hb π (fun a => if l a = j then i else l a) C hC i Finset.univ
  simpa only [Finset.mem_univ,ite_true,abs_of_nonneg (torus_axis_nonneg h hb π C hC)] using ht

theorem torus_axis_pair_nonneg (h : i ≠ j) (hb : 0 ≤ β) (π : Site →+ T)
    {p q : T → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ ∫ η, axisSum i p η * axisSum i q η ∂(torusLaw N β π).toMeasure := by
  have hc : ∀ a : Fin 2, ∀ x, 0 ≤ (![p,q] a) x := by
    intro a x
    fin_cases a
    · exact hp x
    · exact hq x
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    torus_axis_nonneg h hb π ![p,q] hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
