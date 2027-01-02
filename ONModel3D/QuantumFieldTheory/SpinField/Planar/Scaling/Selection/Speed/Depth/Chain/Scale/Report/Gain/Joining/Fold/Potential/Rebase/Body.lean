module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the uncentered marked response at each degree, including a small change of its ordinary field. One moment order controls every uncentered summand and its variation before changing the letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

open Finset Filter MeasureTheory Reference UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays blockSum blockSum_apply canon canon_hasSum advance)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Actual.Update (Layers central vary)
open Actual.Update.Ring (rough rough_nonneg input input_le input_two vary_price Step)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {H U V : Layers A} {m N k d : ℕ} {δ D c C : ℝ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

open NonGaussian
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays zeroMean zeroMean_sum)
open Actual.Update.Power (secantCost secantCost_nonneg)
open Actual.Residual (sum_layers)
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η e t : ℝ} {G : Layers A}

section

theorem term_price [Nonempty A] (h : Screen ν η) (m d k : ℕ) (hk : 0 < k) (he : 0 < e) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {q z : Letters A} {K : Channel (width m) A}
      (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x),
      (∀ S x, 0 < entries z S x) → Step ν hc q z η →
      ∀ {H U : Layers A}, Decays q (input d k) e 1 H → Decays q (input d k) e 1 U →
        Decays z k c C (increment hc hq d H U) ∧
      ∀ {t : ℝ} {G : Layers A}, 0 < t → t ≤ 1 → Decays q (input d k) e t G →
        Decays z k c (t*C) (increment hc hq d (H+G) U - increment hc hq d H U) := by
  obtain ⟨c,hc',C,hC,ht⟩ := tail h m d k hk he (by positivity : (0:ℝ) < 1+((d+1:ℕ):ℝ))
  have h₁ : (1:ℝ) ≤ 1+((d+1:ℕ):ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₂ := mul_nonneg (secantCost_nonneg (d+1)) hC.le
  refine ⟨c,hc',C+secantCost (d+1)*C,add_pos_of_pos_of_nonneg hC h₂,?_⟩
  intro q z K hc hq hz hs H U hH hU
  have hu := hU.mono le_rfl le_rfl h₁
  refine ⟨(ht hc hq hz hs (hH.mono le_rfl le_rfl h₁) hu).mono le_rfl le_rfl
    (le_add_of_nonneg_right h₂),?_⟩
  intro t G ht₀ ht₁ hG
  let F (v : Input A 0) := increment hc hq d v.1.1 v.2.1
  let v : Input A 0 := ((H,0),(U,0))
  let w : Input A 0 := ((t⁻¹ • G,0),(0,0))
  have hG' : Decays q (input d k) e 1 (t⁻¹ • G) := by
    simpa only [abs_of_pos (inv_pos.mpr ht₀),inv_mul_cancel₀ ht₀.ne'] using hG.scale t⁻¹
  have hw (i : ℕ) (hi : i ∈ range (d+1+1)) :
      Decays z k c C (F (v+(i:ℝ) • w)) := by
    change Decays _ _ _ _ (increment hc hq d (H+(i:ℝ) • t⁻¹ • G) (U+(i:ℝ) • 0))
    rw [smul_zero,add_zero]
    refine ht hc hq hz hs ?_ hu
    have ha := sum_layers (Update.Ring.input_pos _ hk) hH (hG'.scale i)
    rw [abs_of_nonneg (Nat.cast_nonneg _),mul_one] at ha
    exact ha.mono le_rfl le_rfl (add_le_add le_rfl
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))))
  have h₀ := Exact.secant hk (Cell.increment_form hc hq 0 d) v w ht₀ ht₁ hC.le hw
  simp only [v,w,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_inv_smul₀ ht₀.ne',smul_zero,add_zero] at h₀
  exact h₀.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hC.le) ht₀.le)

end

section

def body (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (n : ℕ) (H U : Layers A) : Layers A :=
  ∑ i ∈ range n, increment hc hq i H U

def order (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => max (order k n) (input n k)

theorem order_two (k n : ℕ) : 2 ≤ order k n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left ..)

theorem body_next (d : ℕ) (H U : Layers A) : body hc hq (d+1) H U =
    body hc hq d H U + increment hc hq d H U := sum_range_succ _ _

set_option maxHeartbeats 1400000 in
theorem price [Nonempty A] (h : Screen ν η) (m n k : ℕ) (hk : 0 < k) (he : 0 < e) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {q z : Letters A} {K : Channel (width m) A}
      (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x),
      (∀ S x, 0 < entries z S x) → Step ν hc q z η →
      ∀ {H U : Layers A}, Decays q (order k n) e 1 H → Decays q (order k n) e 1 U →
        Decays z k c C (body hc hq n H U) ∧
      ∀ {t : ℝ} {G : Layers A}, 0 < t → t ≤ 1 → Decays q (order k n) e t G →
        Decays z k c (t*C) (body hc hq n (H+G) U - body hc hq n H U) := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,1,one_pos,?_⟩
    intro q z K hc hq hz hs H U hH hU
    simp only [body,range_zero,sum_empty,sub_zero]
    exact ⟨(zero_decays hk).mono le_rfl le_rfl zero_le_one,
      fun ht _ _ => (zero_decays hk).mono le_rfl le_rfl (mul_nonneg ht.le zero_le_one)⟩
  | succ n ih =>
    obtain ⟨a,ha,D,hD,h₁⟩ := ih
    obtain ⟨b,hb,E,hE,h₂⟩ := term_price (A := A) h m n k hk he
    refine ⟨min a b,lt_min ha hb,D+E,add_pos hD hE,?_⟩
    intro q z K hc hq hz hs H U hH hU
    have hl : order k n ≤ order k (n+1) := le_max_left ..
    have hr : input n k ≤ order k (n+1) := le_max_right ..
    have hx := h₁ hc hq hz hs (hH.mono hl le_rfl le_rfl) (hU.mono hl le_rfl le_rfl)
    have hy := h₂ hc hq hz hs (hH.mono hr le_rfl le_rfl) (hU.mono hr le_rfl le_rfl)
    rw [body_next]
    refine ⟨sum_layers hk (hx.1.mono le_rfl (min_le_left ..) le_rfl)
      (hy.1.mono le_rfl (min_le_right ..) le_rfl),?_⟩
    intro t G ht ht' hG
    rw [body_next,add_sub_add_comm,mul_add]
    exact sum_layers hk ((hx.2 ht ht' (hG.mono hl le_rfl le_rfl)).mono
      le_rfl (min_le_left ..) le_rfl)
      ((hy.2 ht ht' (hG.mono hr le_rfl le_rfl)).mono le_rfl (min_le_right ..) le_rfl)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
