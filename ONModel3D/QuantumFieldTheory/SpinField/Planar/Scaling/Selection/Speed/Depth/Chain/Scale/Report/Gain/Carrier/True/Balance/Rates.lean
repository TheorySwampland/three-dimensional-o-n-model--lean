module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single exponential bound for the two types of comparison
errors, including the bounded range of small radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (log exp)
open Meet.Taylor (loss)
open Tier (Route)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A U : Type} [Fintype A] [Fintype U] {m n N s k : ℕ} {κ d D c C L M : ℝ}

def Covers (k N : ℕ) (M d D c C A : ℝ) : Prop :=
  (N < 1024 → 8*M ≤ A) ∧
    (∀ s : ℕ, 64*s ≤ N → N+1 ≤ 128*s →
      2*priceError k s M d D c C ≤ A ∧ 2*tileError k s M d D ≤ A)

theorem rates (hk : 0 < k) (hM : 0 < M) (hd : 0 < d) (hD : 0 ≤ D)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ N : ℕ,
      Covers k N (M*(1+(N:ℝ))^3) d D c C (B*exp (-(a*N))) := by
  let a := min (d/k) (c/k) / 128
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨T,hT,hpow⟩ := power_decay 3 ha
  let U := 8*M*exp (a*1024)
  let V := (1+8*M)*(1+2*D)
  let R := 64*M*(1+C)
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨a/2,by positivity,(U+R+14*V)*T,by positivity,fun N => ?_⟩
  let t := (1+(N:ℝ))^3
  let X := t*exp (-(a*N))
  have ht : 1 ≤ t := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ht' := zero_lt_one.trans_le ht
  have hX : 0 < X := by unfold X; positivity
  have he : U*X+R*X+14*(V*X) ≤ (U+R+14*V)*T*exp (-(a/2*N)) := by
    rw [show U*X+R*X+14*(V*X)=(U+R+14*V)*X by ring,mul_assoc _ T]
    exact mul_le_mul_of_nonneg_left (hpow N (Nat.cast_nonneg _)) (by positivity)
  constructor
  · intro hn
    have hu : 1 ≤ exp (a*1024)*exp (-(a*N)) := by
      rw [← Real.exp_add,← sub_eq_add_neg,← mul_sub]
      exact Real.one_le_exp (mul_nonneg ha.le (sub_nonneg.mpr (by exact_mod_cast hn.le)))
    have hb : 8*(M*t) ≤ U*X := (le_mul_of_one_le_right (by positivity) hu).trans_eq (by
      unfold U X
      ring)
    exact hb.trans (le_trans (by linarith only [mul_pos hR hX,mul_pos hV hX]) he)

  intro s _ hs
  have hf {u : ℝ} (hu : a*128 ≤ u) {j : ℕ} (hj : s ≤ j) : exp (-(u*j)) ≤ exp (-(a*N)) := by
    have hi : (N:ℝ) ≤ 128*j := by exact_mod_cast (show N ≤ 128*j by omega)
    exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left hi ha.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))))
  have had : a*128 ≤ d/k := by unfold a; rw [div_mul_cancel₀ _ (by norm_num)]; exact min_le_left _ _
  have hac : a*128 ≤ c/k := by unfold a; rw [div_mul_cancel₀ _ (by norm_num)]; exact min_le_right _ _
  have hx {j : ℕ} (hj : s ≤ j) : tileError k j (M*t) d D ≤ V*X := by
    have ha' : 1+8*(M*t) ≤ (1+8*M)*t := by linarith only [ht]
    unfold tileError
    refine (mul_le_mul ha' (mul_le_mul_of_nonneg_left (hf had hj) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    unfold V X
    ring
  have hy : 2*(8*(4*(M*t))*((1+C)*exp (-(c/k*s)))) ≤ R*X := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf hac le_rfl) (by positivity)) (by positivity)) zero_le_two).trans_eq ?_
    unfold R X
    ring
  change 2*priceError k s (M*t) d D c C ≤ _ ∧ 2*tileError k s (M*t) d D ≤ _
  rw [priceError]
  constructor
  · linarith only [he,hx (show s ≤ 4*s by omega),hy,mul_pos hU hX,mul_pos hV hX]
  · linarith only [he,hx le_rfl,mul_pos hU hX,mul_pos hR hX,mul_pos hV hX]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
