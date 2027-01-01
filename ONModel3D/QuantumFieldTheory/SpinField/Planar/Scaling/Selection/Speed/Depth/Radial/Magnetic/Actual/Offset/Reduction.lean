module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Wide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the lower cutoff on the small parameter. Below the
cutoff the extra power of the parameter covers the polynomial
price of the entire panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Reference
open Real (exp)
open Reverse (Row Test normAt normAt_mono normAt_nonneg lift)
open Translate (place)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {k j i t u n B H L N o : ℕ} {q : Letters A} {F G : Reverse.Row A N} {C D a T δ : ℝ}
open Integrability (Allowed Fine)
open Critical.Cut (box_subset)

variable {M d b w p : ℕ}

def Reduced (q : Letters A) (t u B L : ℕ) (C : ℝ) (F : Reverse.Row A N) : Prop :=
  ∀ M : ℕ, (M:ℝ) ≤ gain B L →
    ∀ n ≤ room B L, ∀ v ∈ box (spread B L), ∀ (h : τ v (box n) ⊆ box M)
      (f : Test A n), Allowed q t u f →
        ∀ hM : M ≤ N, |F (lift hM (place h f))| ≤ C

theorem Reduced.mono (h : Reduced q t u B L C F) (hw : u ≤ w) :
    Reduced q t w B L C F := by
  intro M hm n hn v hv hi f hf
  obtain ⟨a,ha,hf,hl⟩ := hf
  exact h M hm n hn v hv hi f ⟨a,ha,hf,hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ha.1.le ha.2 (Nat.add_le_add_left hw t))
      (inv_nonneg.mpr (pow_nonneg ha.1.le _)))⟩

theorem reduce (hq : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (hC : 0 ≤ C) (h₀ : Fine q p d (t+1) b C F) (h₁ : Local q k t u H L D F)
    (hb : B ≤ H) (hd : d*B ≤ H) (he : C*2^d ≤ D) :
    Reduced q t (max u (b+1)) B L D F := by
  intro M hm n hn v hv hi f hf hM'
  obtain ⟨a,ha,hf,hl⟩ := hf
  have hp := pow_pos ha.1 t
  have hT := (inv_pos.mpr hp).le
  by_cases h : gain (-(H:ℝ)) L ≤ a
  · have ht : Input q k t (max u (b+1)) a ((a^t)⁻¹) f :=
      ⟨ha.1,ha.2,hT,Reverse.normAt_bound _ _ hT hf,hl⟩
    have hv' := box_subset (spread_mono hb _) hv
    have hs := h₁ n (hn.trans (room_mono hb _)) v hv' (hi.trans (box_subset hM')) f h
      (ht.mono le_rfl (le_max_left ..))
    rw [mul_inv_cancel₀ hp.ne',mul_one] at hs
    exact hs
  have hm' : a ≤ exp (-(d*(B*(L:ℝ)))) := by
    refine (le_of_not_ge h).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul,← mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Nat.cast_nonneg _))
  have hp' : t+1+b ≤ t+max u (b+1) := by omega
  have hl' : normAt q 1 (place hi f) ≤ a^(t+1+b)*(a^t)⁻¹ := by
    rw [Translate.norm_place hq hh one_pos]
    exact hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.1.le ha.2 hp') hT)
  have hs := h₀ M hM' (place hi f) a ha _ hT
    (Reverse.normAt_bound _ _ hT fun x => hf _) hl'
  rw [pow_succ,mul_right_comm (a^t),mul_inv_cancel₀ hp.ne',one_mul,mul_comm] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans
    ((Integrability.wide_price (by positivity) (Nat.cast_nonneg _) hm hC d).trans he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
