module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the entire requested seminorm in a single radius change.
Each factor contributes its length only once, even along a long chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost

open Finset WordJet PowerSeries Real
open Cut (Program Slot)
open Cut.Program (gain gain_one gain_power)
open scoped Classical

variable {α β : Type} {P : Program α β} {n j k : ℕ} {M K V δ H Λ σ : ℝ}
    {f g : Slot α β → Direction}

theorem radius_change (h : P.Budget n V) (hK : 1 ≤ K) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : P.Sized f k K M) (hg : P.Sized g k K M)
    (hd : ∀ i, ∀ t ∈ P.factors i, testNorm k 1 (f t - g t) ≤ δ * K^Cut.length t) :
    testNorm k 1 (P.finish C f - P.finish C g) ≤
      M^k * (V * (δ * (2*(2*K))^(n+1))) := by
  have hr := Refine.recover_radius (inv_pos.mpr (zero_lt_one.trans_le hM))
    (inv_le_one_of_one_le₀ hM) k (P.finish C f - P.finish C g)
  rw [inv_inv] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hM) _))
  refine Cut.Program.finish_change h (fun x => by simp [testNorm])
    (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hδ fun i t ht =>
    ⟨hf.small hK hM i t ht,hg.small hK hM i t ht,?_⟩
  exact ((Cut.Program.contract _ hM).trans (hd i t ht)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hK) (le_mul_of_one_le_left
      (zero_le_one.trans hK) (by norm_num)) _) hδ)

theorem recover (h : P.Paid Λ (2*(2*K)) H) (hK : 1 ≤ K) (hσ : 0 ≤ σ)
    (hf : P.Sized f k K (gain k j σ)) (hg : P.Sized g k K (gain k j σ))
    (hd : ∀ i, ∀ t ∈ P.factors i,
      testNorm k 1 (f t - g t) ≤ exp (-(2*σ)*j) * K^Cut.length t) :
    testNorm k 1 (P.finish C f - P.finish C g) ≤ exp (H*Λ - σ*j) := by
  obtain ⟨n,V,hb,hv⟩ := h
  refine (radius_change hb hK (gain_one hσ _ _) (exp_pos _).le hf hg hd).trans ?_
  rw [mul_left_comm V,← mul_assoc,show H*Λ - σ*j = σ*j + -(2*σ)*j + H*Λ by ring,
    exp_add,exp_add]
  have hp := P.variation_nonneg.trans hb.signed
  exact mul_le_mul (mul_le_mul_of_nonneg_right (gain_power hσ k j) (exp_pos _).le) hv
    (mul_nonneg hp (pow_nonneg (by linarith only [hK]) _)) (by positivity)

theorem absorbed (hH : 0 ≤ H) (hσ : 0 < σ)
    (hj : Meet.Weight.start (H / (σ/2)) Λ ≤ j) :
    exp (H*Λ - σ*j) ≤ exp (-(σ/2)*j) := by
  have h₀ : H/(σ/2)*Λ ≤ j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (div_nonneg hH (half_pos hσ).le)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))
  rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos hσ)] at h₀
  exact exp_le_exp.mpr (by linarith only [h₀])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost
end
