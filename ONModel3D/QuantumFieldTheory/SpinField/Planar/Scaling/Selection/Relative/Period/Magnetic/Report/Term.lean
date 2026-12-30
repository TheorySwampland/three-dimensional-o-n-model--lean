module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each active subset contributes the same type of bound after
summing over all color choices and all principal parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
open Packing (chargeSet)

theorem charge_mul (K B α : ℝ) (s : Finset (Grid m)) :
    chargeSet (K*B) α s = K^s.card * chargeSet B α s := by
  rw [← prod_const,chargeSet,chargeSet,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

theorem sum_assign (E : Type) [Fintype E] (s : Finset (Grid m)) (A B C α : ℝ) :
    (∑ _ : Fin s.card → E, A * (B * chargeSet C α s)) =
      A * (B * chargeSet (Fintype.card E * C) α s) := by
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,charge_mul]
  ring

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def fullCost (D M α : ℝ) :=
  (Fintype.card (Mode A) : ℝ) * (Fintype.card Bool * (2*S.cost D M α))

variable {S} {α D t M : ℝ}

theorem Estimate.fullCost_pos (h : S.Estimate D α) (hM : 0 < M) : 0 < S.fullCost D M α := by
  have hc := h.cost_pos hM
  unfold fullCost
  positivity

variable {z w : ℝ × (A → Mass F u)} (h : S.Estimate D α)
    (ht : 0 ≤ t) (hM : 0 < M) (hp : Paired t M z w)
    (d : Bool) (c : A) (θ : Θ) (s : Active m S.r)
    (j : Fin s.val.card → Mode A) (b : Fin s.val.card → Bool)

include h ht hM hp

theorem Estimate.portion :
    Paired t (‖S.weights.amp c θ‖ * Real.exp S.η.val *
      (reduction m σ d * chargeSet (2*S.cost D M α) α s.val))
    (S.portion d S.op.base z c θ s j b) (S.portion d S.op.base w c θ s j b) := by
  have hc := (chargeSet_pos (α := α) (mul_pos (by norm_num : (0:ℝ) < 2)
    (h.cost_pos hM)) s.val).le
  by_cases he : principal b = d
  · subst d
    rw [Step.portion,Step.portion,ite_eq_left rfl,ite_eq_left rfl]
    let v i := D * rate F Δ σ (S.depth s j i) (j i) (b i) * M
    have hl i := (hp.linear (S.op.part S.mark (S.depth s j i) (j i) (b i) S.op.base)).mono ht
      (show _ ≤ v i from mul_le_mul_of_nonneg_right (h.uniform.part _ _ _) hM.le)
    have hh := paired_stack (s := s.val) (S.layout s j) S.η S.protect S.region.small ht
      (S.weights.amp c θ) (fun i => S.weights.z θ (Report.site s.val i) (j i))
      (e := fun i => reduction m σ (b i)) hl
      (fun i => h.site hM.le θ s.val (Report.site s.val i) (j i) (b i))
    exact hh.mono ht (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (reduction_product m h.gap b) hc) (by positivity))
  rw [Step.portion,Step.portion,ite_eq_right he,ite_eq_right he]
  exact Paired.zero ht (mul_nonneg (by positivity) (mul_nonneg (reduction_pos _ _ _).le hc))

theorem Estimate.subset :
    Paired t (‖S.weights.amp c θ‖ * Real.exp S.η.val *
      (reduction m σ d * chargeSet (S.fullCost D M α) α s.val))
    (∑ j, ∑ b, S.portion d S.op.base z c θ s j b)
    (∑ j, ∑ b, S.portion d S.op.base w c θ s j b) := by
  have hb := Paired.sum (s := univ) (fun j _ => Paired.sum (s := univ)
    (fun b _ => h.portion ht hM hp d c θ s j b))
  simp only [sum_assign] at hb
  exact hb

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
