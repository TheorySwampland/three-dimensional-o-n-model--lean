module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Carry a small centered error between actual laws, preserving its scalar with only one power of loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)

open Meet (PositiveScale depth window)
open Actual.Residual (absorb_nat)
open scoped Topology
variable {I : Type} {l : Filter I} {z : I → ℝ}

variable {p q : I → Letters A} {F : I → Layers A} {c : I → ℝ} {y : I → ℝ}

set_option maxHeartbeats 1400000 in
theorem transfer (hy : PositiveScale l y) (hp : ∀ i L x, 0 < entries (p i) L x)
    (hq : ∀ i L x, 0 < entries (q i) L x)
    (hne : ∀ n ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance n a (p i) (q i) ≤ y i)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hd : 0 < d) (hC : 0 < C)
    (hF : ∀ᶠ i in l, Decays (p i) (2*k) d C (F i))
    (h : ∀ᶠ i in l, NormLE (p i) k (y i^m) (summed (p i) (F i)-c i • (Hilbert.tests (p i)).one)) :
    ∀ᶠ i in l, NormLE (q i) k (y i^(m-1))
      (summed (q i) (sharpen (p i) (q i) (F i))-c i • (Hilbert.tests (q i)).one) := by
  have hk' : 0 < k := by omega
  let J := (m+1)*k
  have hJ : 2 ≤ J := hk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
  obtain ⟨a,ha⟩ := hne (2*J) (by omega)
  obtain ⟨b,hb⟩ := hne J hJ
  obtain ⟨L,_,_,hcut⟩ := Variation.choose_radius hy hd one_pos (mul_pos two_pos hC) m
  have he := count hy L a m (by positivity : 0 ≤ 4*3^J*C)
  have hf := power hy L b m (by positivity : 0 ≤ (C+1)*(2*3^J))
  filter_upwards [hF,h,hcut,ha,hb,he,hf,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by omega : m-1 < m) 7] with i hF h hcut ha hb he hf hp' hl h₇
  have hF' := hF.mono (by omega : k ≤ 2*k) le_rfl le_rfl
  have ht : NormLE (p i) k C (summed (p i) (F i)) := by
    simpa only [range_zero,sum_empty,sub_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,
      mul_one] using layers_tail hk hd hF' 0
  have hc := ht.sub h hk'
  rw [sub_sub_cancel] at hc
  have hv := (constant_size (hp i) hk' hc).trans (add_le_add le_rfl (pow_le_one₀ hp'.le hl))
  refine NormLE.mono (pass (hp i) (hq i) hk hd hF' h hcut.2 ?_ ?_) h₇
  · rw [← mul_assoc] at he
    exact (partial_bound (hp i) (hq i) hd hF hk' (Nat.succ_pos m) ha _).trans he
  exact (constant_loss (hq i) hk' (Nat.succ_pos m) hb hv _).trans hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
