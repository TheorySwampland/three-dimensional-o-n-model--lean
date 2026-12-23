module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite walks on the line with independent increments. The common law of the increments may have mass below one. Cutting, reversal and the first increment are measure preserving on the increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set
open scoped ENNReal

variable {n a b : ℕ} {h : ℝ}

/-- The position after the first `j` increments. -/
def pos (x : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i : Fin n, if (i:ℕ) < j then x i else 0

@[simp] theorem pos_zero (x : Fin n → ℝ) : pos x 0 = 0 := by simp [pos]

theorem measurable_pos (j : ℕ) : Measurable (fun x : Fin n → ℝ => pos x j) := by
  unfold pos
  refine Finset.measurable_sum _ fun i _ => ?_
  split
  · exact measurable_pi_apply i
  · exact measurable_const

theorem pos_cons (t : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    pos (Fin.cons t x : Fin (n+1) → ℝ) (j+1) = t + pos x j := by
  simp [pos,Fin.sum_univ_succ]

theorem pos_append_left (x : Fin a → ℝ) (y : Fin b → ℝ) {j : ℕ} (hj : j ≤ a) :
    pos (Fin.append x y) j = pos x j := by
  simp only [pos,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
    Fin.val_natAdd]
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem pos_append_right (x : Fin a → ℝ) (y : Fin b → ℝ) (j : ℕ) :
    pos (Fin.append x y) (a+j) = pos x a + pos y j := by
  simp only [pos,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
    Fin.val_natAdd,add_lt_add_iff_left]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left (by omega),ite_eq_left i.isLt]

theorem pos_reverse (x : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) :
    pos (fun i => -x (Fin.rev i)) j = pos x (n-j) - pos x n := by
  have he : pos (fun i => -x (Fin.rev i)) j = ∑ i : Fin n, if n-j ≤ (i:ℕ) then -x i else 0 := by
    unfold pos
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev]
    have hi := i.isLt
    by_cases h : n-j ≤ (i:ℕ)
    · rw [ite_eq_left h,ite_eq_left (by omega)]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  rw [he,pos,pos,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left i.isLt]
  by_cases h : n-j ≤ (i:ℕ)
  · rw [ite_eq_left h,ite_eq_right (by omega),zero_sub]
  · rw [ite_eq_right h,ite_eq_left (by omega),sub_self]

variable (μ : Measure ℝ) [SigmaFinite μ]

abbrev path (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => μ

/-- Integrate the first increment last. -/
theorem lintegral_cons {F : (Fin (n+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂path μ (n+1)) = ∫⁻ t, ∫⁻ x, F (Fin.cons t x) ∂path μ n ∂μ := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← he.lintegral_comp hF]
  have hh (p : ℝ × (Fin n → ℝ)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p =
        (Fin.cons p.1 p.2 : Fin (n+1) → ℝ) := by
    exact Fin.insertNth_zero (α := fun _ : Fin (n+1) => ℝ) p.1 p.2
  have hm := hF.comp he.measurable
  simp only [Function.comp_def,hh] at hm ⊢
  exact lintegral_prod (μ := μ) (ν := path μ n)
    (fun p : ℝ × (Fin n → ℝ) => F (Fin.cons p.1 p.2)) hm.aemeasurable

theorem append_preserving :
    MeasurePreserving (fun p : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append p.1 p.2)
      ((path μ a).prod (path μ b)) (path μ (a+b)) := by
  have hm : Measurable (fun p : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [Fin.append_right]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun p : (Fin a → ℝ) × (Fin b → ℝ) => Fin.append p.1 p.2) ⁻¹' univ.pi s =
      (univ.pi fun i => s (Fin.castAdd b i)) ×ˢ (univ.pi fun i => s (Fin.natAdd a i)) := by
    ext p
    simp only [mem_preimage,mem_univ_pi,mem_prod,Fin.forall_fin_add,Fin.append_left,
      Fin.append_right]
  rw [he,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

/-- The two parts of a walk are independent. -/
theorem path_append {A : Set (Fin a → ℝ)} {B : Set (Fin b → ℝ)} {S : Set (Fin (a+b) → ℝ)}
    (hm : MeasurableSet S) (hS : ∀ x y, Fin.append x y ∈ S ↔ x ∈ A ∧ y ∈ B) :
    path μ (a+b) S = path μ a A * path μ b B := by
  rw [← (append_preserving μ).measure_preimage hm.nullMeasurableSet,← Measure.prod_prod]
  congr 1
  ext p
  exact hS p.1 p.2

theorem reverse_preserving (hμ : μ.map (fun t => -t) = μ) :
    MeasurePreserving (fun (x : Fin n → ℝ) i => -x (Fin.rev i)) (path μ n) (path μ n) := by
  have h₁ := measurePreserving_piCongrLeft (fun _ : Fin n => μ) Fin.revPerm
  have h₂ := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => μ)
    (fun _ => (⟨measurable_neg,hμ⟩ : MeasurePreserving (fun t : ℝ => -t) μ μ))
  have h := h₂.comp h₁
  convert h using 1
  ext x i
  simp only [Function.comp_apply]
  congr 1
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) Fin.revPerm x (Fin.rev i)
  simpa only [Fin.revPerm_apply,Fin.rev_rev] using this.symm

theorem path_univ_le (hμ : μ univ ≤ 1) (n : ℕ) : path μ n univ ≤ 1 := by
  rw [Measure.pi_univ,Finset.prod_const]
  exact pow_le_one' hμ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
