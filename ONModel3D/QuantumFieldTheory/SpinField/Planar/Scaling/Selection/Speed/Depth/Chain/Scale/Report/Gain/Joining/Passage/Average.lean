module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Weight
import Mathlib.Tactic.Positivity

/-! Reuse the finite group average as the input at the following
level. Convexity preserves the integrated positive part without
any charge for the number of orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Carrier.Tier (Symmetric average rotate average_apply)
open Carrier.Spin (carryWord)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add site_box)
open Meet.Reading (project)
open Reflect (slice windowField partialField)
open Reflect.Trial (payment payment_mono payment_scale payment_sum Admissible)
open Trial (Strong Large Transfer defect)

variable {A : Type} [Nonempty A] {m n r L R B M C₀ L₀ : ℕ}
    {β : Group3 →* Equiv.Perm A} {i : Site} {f : ∀ s, Word A s → ℝ} {D η K c : ℝ}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {ξ : Word A R → Word A R → ℝ}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem defect_average (β : Group3 →* Equiv.Perm A) (p : Letters A)
    (f : ∀ s, Word A s → ℝ) (L n : ℕ) (x z : Word A R) :
    defect p (average β f) L n x z =
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g, defect p (rotate β g f) L n x z := by
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  simp only [defect,average_window,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_sub,inv_mul_cancel_left₀ hc.ne']

theorem strong_average (hs : Symmetric β p) (h : Strong p f L m r n R η)
    (hw : n+m ≤ R) (ha : n+3*L ≤ R) :
    Strong p (average β f) L m r n R η := by
  intro D hD ξ hξ
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  let F (g : Group3) (x z : Word A R) := max 0 (defect p (rotate β g f) L n x z)
  have ht (g : Group3) : payment ξ (F g) ≤ D*η := strong_rotate hs g h hw ha D hD ξ hξ
  refine le_trans (payment_mono hξ.nonneg (G := fun x z =>
    (Fintype.card Group3:ℝ)⁻¹ * ∑ g, F g x z) ?_) ?_
  · intro x z _
    rw [defect_average]
    exact max_le (mul_nonneg (inv_pos.mpr hc).le (sum_nonneg fun _ _ => le_max_left _ _))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_max_right _ _) (inv_pos.mpr hc).le)
  rw [payment_scale,payment_sum ξ univ F]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => ht g) (inv_pos.mpr hc).le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne']

theorem large_average (hs : Symmetric β p) (h : Large p f L M R η)
    (hM : 1 ≤ M) (hR : M*L^4 ≤ R) :
    Large p (average β f) L M R η := by
  have hl : L ≤ R := (show L ≤ L^4 by
    rcases Nat.eq_zero_or_pos L with h|h
    · simp [h]
    exact le_self_pow₀ h (by decide)).trans ((Nat.le_mul_of_pos_left _ hM).trans hR)
  exact strong_average hs h (by omega) (by omega)

variable {q : Letters A} {g : ∀ s, Word A s → ℝ}

theorem transfer_average (hs : Symmetric β p) (hM : 1 ≤ M) (hc : M ≤ C₀)
    (h : Transfer p (average β f) q g B M M C₀ L₀ K c) :
    Transfer p f q g B M M C₀ L₀ K c := by
  intro L L' R hL ha hR η hf
  exact h L L' R hL ha hR η (large_average hs hf hM
    ((Nat.mul_le_mul_right _ hc).trans (ha.fits hR)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
