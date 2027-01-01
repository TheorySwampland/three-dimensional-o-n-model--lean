module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Fine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reprice the first panel with the small first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Reverse (normAt normAt_mono normAt_lift lift)
open Actual.Update (Layers posterior vary)
open Actual.Update.Ring (input moment_iff input_le energy_price marginal read_fibre rough)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d n t l j s : ℕ} {δ D M a B : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)


open Update.Dual (reach reach_pos reach_bound)
open Update.Ring (span posterior_price)

def tariff (m d : ℕ) := price d * (8*1*Update.Dual.reach m d 0 ^ 3)^d

theorem tariff_nonneg (m d : ℕ) : 0 ≤ tariff m d :=
  mul_nonneg (price_nonneg _) (by have := reach_pos m d 0; positivity)

theorem budget_le (m d N : ℕ) : budget m d N ≤ tariff m d * (1+N)^(3*d) := by
  have h₀ := reach_bound m (show N ≤ 0 + span d*N by
    rw [zero_add]
    exact Nat.le_mul_of_pos_left _ (Update.Ring.span_pos d))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 3)
      (show 0 ≤ 8*(1:ℝ) by norm_num)) d) (price_nonneg d)).trans_eq ?_
  unfold tariff
  rw [mul_pow (Update.Dual.reach m d 0) _ 3,← mul_assoc (8*(1:ℝ)),mul_pow (8*1*_) _ d,pow_mul]
  ring

def field_order (n k t l : ℕ) := max (input n k) (2^(exponent n (t+1+l))*2)

include hz in
theorem local_bound {F : Reverse.Row A s}
    (hh : Homogeneous q) (ht : K.push q = z) (hk : 2 ≤ k)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (hH : Decays q (field_order n k t l) δ 1 H)
    (hF : Fine z k d (t+1) l D F) (hD : 0 ≤ D)
    (hn : j ≤ N) (hs : N ≤ s) (f : Word A j → ℝ)
    (hB : 0 ≤ B) (h : normAt q (input n k) f ≤ B)
    (hl : normAt q 1 f ≤ a^(t+(l+n+2))*B) :
    |F (lift hs (posterior hc hq N n H (lift hn f)))| ≤
      D*tariff m n*(1+(N:ℝ))^(d+3*n)*(a^(t+1)*B) := by
  have hp := panel (t := t+1+l) hc hq hz hh ht ha ha' hδ hk
    (hH.mono (le_max_right _ _) le_rfl le_rfl) hn f h
    (by rwa [show t+1+l+n+1 = t+(l+n+2) by omega])
  have h₀ := posterior_price hc hq hz hh ht (by omega : 0 < k) hδ one_pos
    (hH.mono (le_max_left _ _) le_rfl le_rfl) hn f
  have hu := h₀.trans (mul_le_mul (rough_le _ _ _) h (Reverse.normAt_nonneg ..)
    ((Update.Ring.rough_nonneg m n N one_pos).trans (rough_le _ _ _)))
  refine (hF _ hs _ a ⟨ha,ha'⟩ _ ((Reverse.normAt_nonneg ..).trans hu) hu hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (budget_le m n N) hB) (pow_nonneg ha.le _))
    (show 0 ≤ D*(1+(N:ℝ))^d by positivity)).trans_eq ?_
  rw [pow_add (1+(N:ℝ))]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
