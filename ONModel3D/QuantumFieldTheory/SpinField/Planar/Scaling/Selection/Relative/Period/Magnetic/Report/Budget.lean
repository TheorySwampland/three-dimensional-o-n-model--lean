module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Term
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over the active sites and the Fourier frequencies.
The final bound depends on the width only through the common
channel and geometric constants. -/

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
open Packing (chargeSet grid_total budget)

variable {α D t M : ℝ}

theorem Paired.pi {I E : Type} [Fintype I] [NormedAddCommGroup E] {f g : I → E}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hp : ∀ i, Paired t M (f i) (g i)) :
    Paired t M f g :=
  ⟨(pi_norm_le_iff_of_nonneg hM).mpr fun i => (hp i).left,
    (pi_norm_le_iff_of_nonneg hM).mpr fun i => (hp i).right,
    (pi_norm_le_iff_of_nonneg (mul_nonneg ht hM)).mpr fun i => (hp i).diff⟩

theorem Paired.ball {E : Type} [NormedAddCommGroup E] {x y : E}
    (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : Paired ‖x-y‖ M x y :=
  ⟨hx,hy,le_mul_of_one_le_right (norm_nonneg _) hM⟩

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def bound (D M α : ℝ) :=
  S.C * Real.exp S.η.val * budget (S.fullCost D M α * Packing.rate 27 α) α

variable {S} (h : S.Estimate D α)

include h

theorem Estimate.bound_nonneg (hM : 0 < M) : 0 ≤ S.bound D M α := by
  refine mul_nonneg (mul_pos S.positive (Real.exp_pos _)).le ?_
  have hb := mul_pos (h.fullCost_pos hM) (Packing.rate_pos (by norm_num : (0:ℝ) ≤ 27) h.summable)
  exact tsum_nonneg fun _ => Packing.term_nonneg hb.le _

theorem Estimate.sum_bound (hM : 0 < M) (d : Bool) (c : A) :
    (∑ θ, ∑ s : Active m S.r, ‖S.weights.amp c θ‖ * Real.exp S.η.val *
      (reduction m σ d * chargeSet (S.fullCost D M α) α s.val)) ≤
    S.bound D M α * reduction m σ d := by
  have hd := reduction_pos m σ d
  have hf := h.fullCost_pos hM
  simp only [← mul_sum]
  rw [← sum_mul,← sum_mul,sum_coe_sort]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (S.weights.total c) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (grid_total hf h.nonneg h.summable (zone m S.r)) hd.le)
    (mul_nonneg hd.le (sum_nonneg fun s _ => (chargeSet_pos hf s).le))
    (mul_pos S.positive (Real.exp_pos _)).le).trans_eq ?_
  unfold bound
  ring

theorem Estimate.collect (ht : 0 ≤ t) (hM : 0 < M)
    {z w : ℝ × Y} (hp : Paired t M z w) (d : Bool) :
    Paired t (S.bound D M α * reduction m σ d)
      (S.collect d S.op.base z) (S.collect d S.op.base w) := by
  refine Paired.pi ht (mul_nonneg (h.bound_nonneg hM) (reduction_pos _ _ _).le) fun c => ?_
  have hh := Paired.sum (s := univ) (fun θ _ => Paired.sum (s := univ)
    (fun s _ => h.subset ht hM hp d c θ s))
  exact hh.mono ht (h.sum_bound hM d c)

theorem Estimate.leading (hM : 1 ≤ M) {a b : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    Paired ‖a-b‖ (S.bound D M α) (S.leading S.op.base a) (S.leading S.op.base b) := by
  have ht (x : ℝ) : ‖(x,(0:Y))‖ = ‖x‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hz : Paired ‖a-b‖ M (a,(0:Y)) (b,0) := by
    have hl := Paired.ball hM (show ‖(a,(0:Y))‖ ≤ M by rwa [ht])
      (show ‖(b,(0:Y))‖ ≤ M by rwa [ht])
    rwa [Prod.mk_sub_mk,sub_zero,ht] at hl
  have hs := h.collect (norm_nonneg _) (one_pos.trans_le hM) hz true
  rwa [show reduction m σ true = 1 by rfl,mul_one] at hs

theorem Estimate.error (hM : 1 ≤ M) {z w : ℝ × Y} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    Paired ‖z-w‖ (S.bound D M α * saving m σ)
      (S.collect false S.op.base z) (S.collect false S.op.base w) :=
  h.collect (norm_nonneg _) (one_pos.trans_le hM) (Paired.ball hM hz hw) false

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
