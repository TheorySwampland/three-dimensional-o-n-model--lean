module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Code
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity

/-! Prepend a first choice from a finite set without altering the individual comparison constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect

variable {m d h H : ℕ} {B c x z : ℝ}

theorem Term.raise (ht : Term m d B c x z) (hb : 0 ≤ B) :
    Term m (d+1) B c x z := by
  cases ht with
  | matched f x z hn hf hx hz he =>
    exact .matched f x z (hn.trans (Nat.le_succ _)) (hf.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (by simp : (1:ℝ) ≤ m+1) (Nat.le_succ _)) hb)) hx hz he

theorem Early.witness (ht : Early m d h B c x z) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → ℝ),
      Fintype.card I ≤ Fintype.card (Code m d h) ∧
      x = ∑ i, u i ∧ z = ∑ i, v i ∧ ∀ i, Term m d B c (u i) (v i) := by
  cases ht with
  | pair f hi u v h =>
    exact ⟨_,inferInstance,u,v,Fintype.card_le_of_injective _ hi,rfl,rfl,h⟩

theorem code_step (m d h H : ℕ) :
    H * Fintype.card (Code m d h) ≤ Fintype.card (Code m (d+1) (H+h)) := by
  simp only [Code,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  rw [pow_succ']
  exact Nat.mul_le_mul
    (Nat.le_succ_of_le ((Nat.le_add_right H h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) _)

theorem Early.sum {I : Type} (S : Finset I) {u v : I → ℝ}
    (hs : S.card ≤ H) (hb : 0 ≤ B) (ht : ∀ i ∈ S, Early m d h B c (u i) (v i)) :
    Early m (d+1) (H+h) B c (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  choose J hj a b hu ha hb' he using fun i : ↥S => (ht i i.property).witness
  let : ∀ i, Fintype (J i) := hj
  have hc : Fintype.card (Σ i, J i) ≤ Fintype.card (Code m (d+1) (H+h)) := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (code_step m d h H)
    refine (sum_le_sum (s := univ) fun i _ => hu i).trans ?_
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have hd : ∑ i ∈ S, u i = ∑ p : Σ i, J i, a p.1 p.2 := by
    rw [Fintype.sum_sigma,← Finset.sum_coe_sort]
    exact sum_congr rfl fun i _ => ha i
  have hg : ∑ i ∈ S, v i = ∑ p : Σ i, J i, b p.1 p.2 := by
    rw [Fintype.sum_sigma,← Finset.sum_coe_sort]
    exact sum_congr rfl fun i _ => hb' i
  rw [hd,hg]
  exact .pair f f.injective _ _ fun p => (he p.1 p.2).raise hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
