module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Remove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the polynomial price of a primitive before changing its law, and restore the original mark afterwards. Recover a small exponentially decaying representative, at arbitrary prescribed accuracy, from a moment estimate and a separate tail bound. -/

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
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside expand_crop flow)
open Chain.Scale.Report.Gain.Carrier (lp_localize sharp_translate translated_mean)
open Meet.Restart.Layer (translate)
open StatisticalMechanics (move moveIndex)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Sample)
open UniqueCFT.Report
variable {N s : ℕ} {u : Site}

open Meet (PositiveScale depth)
open Actual.Residual (absorb_nat)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts slim_layers)
open Chain.Scale.Report.Gain.Carrier.Tier (lp_smul)
variable {I : Type} {l : Filter I} {z : I → ℝ}
    {hP : Homogeneous p} {hQ : Homogeneous q}

open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Chain.Scale.Report.Gain.Carrier.Tier (Slim decays_sub)
open Chain.Scale.Report.Gain.Carrier.Contact (summed_canon)
open Actual.Residual (Rep)
variable {u₀ : ℕ} {ε : ℝ} {G : Layers A}

section

theorem scale_price (hy : PositiveScale l z) (u : ℕ) :
    ∀ᶠ i in l, |z i^(u+1)| * 2 ≤ 1 ∧ |z i^(u+1)| * z i^(-(u:ℝ)) ≤ 1 ∧
      |(z i^(u+1))⁻¹| * 4 ≤ z i^(-((u+2:ℕ):ℝ)) := by
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by omega : 0 < u+1) 2,absorb_nat hy (by decide : 0 < 1) 4]
    with i hi hl ha hb
  rw [pow_zero] at ha
  rw [pow_zero,pow_one] at hb
  have ht := (pow_pos hi (u+1)).ne'
  rw [abs_of_pos (pow_pos hi _),abs_of_pos (inv_pos.mpr (pow_pos hi _)),
    Real.rpow_neg hi.le,Real.rpow_neg hi.le,Real.rpow_natCast,Real.rpow_natCast]
  refine ⟨(mul_comm ..).le.trans ha,?_,?_⟩
  · rw [pow_succ',mul_assoc,mul_inv_cancel₀ (pow_pos hi _).ne',mul_one]
    exact hl
  rw [inv_mul_le_iff₀ (pow_pos hi _),pow_succ _ (u+1),mul_inv,
    ← mul_assoc,mul_inv_cancel₀ ht,one_mul]
  rw [← one_div, le_div_iff₀ hi]
  exact hb

variable {P Q : I → Letters A} (hP' : ∀ i, Homogeneous (P i)) (hQ' : ∀ i, Homogeneous (Q i))
include hP' hQ'

theorem translate_price (hy : PositiveScale l z)
    (hp' : ∀ i L x, 0 < entries (P i) L x) (hq' : ∀ i L x, 0 < entries (Q i) L x)
    (hne : ∀ n ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance n a (P i) (Q i) ≤ z i)
    (hk : 2 ≤ k) (hd : 0 < d) (u m : ℕ) :
    ∀ᶠ i in l, ∀ {F : Layers A}, Decays (P i) (2*k) d 2 F →
    Shifts (hP' i) (2*k) d (z i^(-(u:ℝ))) (summed (P i) F) →
    ApproxShifts (hQ' i) (hq' i) k d (z i^(-((u+2:ℕ):ℝ))) (z i^m)
      (summed (Q i) (sharpen (P i) (Q i) F)) := by
  have h := common hP' hQ' hy hp' hq' hne hk hd (u+1+m+1)
  filter_upwards [hy.pos,h,scale_price hy u,
    Perturb.Pick.lower (d := u+1) (k := m) (C := feeShift) hy (Nat.lt_succ_self (u+1+m))]
    with i hi h ht hs F hF hG
  obtain ⟨N,hN⟩ := h
  have ha := (hF.scale (z i^(u+1))).mono le_rfl le_rfl ht.1
  have hb := (Residual.shift_scale hG (z i^(u+1))).mono le_rfl le_rfl ht.2.1
  rw [← summed_scale] at hb
  have hv := Residual.scale_approx (by omega : 1 ≤ k) (hN.shifts (hq' i) hd hk ha hb)
    (z i^(u+1))⁻¹
  rw [sharpen_smul,summed_scale,inv_smul_smul₀ (pow_pos hi _).ne'] at hv
  exact hv.mono le_rfl ht.2.2 hs

end

section

theorem improve (hy : PositiveScale l z) (hd : 0 < d) (hD : 0 < D) (m u : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ i in l,
    ∀ {q : Letters A} {hp : ∀ L x, 0 < entries q L x} {hQ : Homogeneous q}
      {k : ℕ} {X : Hilbert q}, 1 ≤ k → Slim hp (2*k) d D X →
      ApproxShifts hQ hp (2*k) d (z i^(-(u:ℝ))) (z i^(m+2)) X →
      Rep hQ k c (z i^m) (d/2) (z i^(-((u+1:ℕ):ℝ))) X := by
  have hg : ((m+1:ℕ):ℝ) < ((m+2:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self (m+1)
  obtain ⟨c,hc,C,_,h⟩ := Residual.smooth_canon hd hg ((u+1:ℕ):ℝ)
  refine ⟨c,hc,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,Residual.allowance hy d hD u,
    absorb_nat hy (Nat.lt_succ_self m) C] with i hi hs hr hC q hp hQ k X hk ht ha
  rw [← sub_zero X] at ht ha
  have hx := (pow_le_pow_of_le_one hi.le hs (by omega : 2 ≤ m+2)).trans hr.2.1
  obtain ⟨Z,hZ,hz,hshift⟩ := ha.remove hk hd ht hr.1 hx hr.2.2
  have hu := h hi hs (by omega : 1 ≤ 2*k) hZ (by rw [Real.rpow_natCast]; exact hz)
  rw [Real.rpow_natCast] at hu
  rw [zero_add,← summed_canon hp hk hc hu] at hshift
  exact ⟨_,hu.mono le_rfl le_rfl hC,hshift⟩

theorem improve_scalar (hy : PositiveScale l z) (hd : 0 < d) (m : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ i in l,
    ∀ {q : Letters A} {hp : ∀ L x, 0 < entries q L x} {k : ℕ} {X : Hilbert q} {a : ℝ},
      1 ≤ k → Slim hp (2*k) d D X →
      NormLE q (2*k) (z i^(m+2)) (X - a • (Hilbert.tests q).one) →
      Source.Bound q k c (z i^m) (X - a • (Hilbert.tests q).one) := by
  have hg : ((m+1:ℕ):ℝ) < ((m+2:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self (m+1)
  obtain ⟨c,hc,C,_,h⟩ := Residual.smooth_canon hd hg 1
  refine ⟨c,hc,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (by decide : 0 < 1) D,absorb_nat hy (Nat.lt_succ_self m) C]
    with i hi hs h₁ hC q hp k X a hk ht ha
  have hD' : D ≤ z i^(-(1:ℝ)) := by
    rw [Real.rpow_neg hi.le,Real.rpow_one,← one_div, le_div_iff₀ hi]
    simpa only [pow_zero,pow_one] using h₁
  have he := Chain.Scale.Report.Gain.Carrier.Balance.slim_remove_scalar
    (ht.mono le_rfl hD') ha ((pow_le_one₀ hi.le hs).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hi hs (by norm_num)))
  have hu := h hi hs (by omega : 1 ≤ 2*k) he (by rw [Real.rpow_natCast]; exact ha)
  rw [Real.rpow_natCast] at hu
  exact ⟨_,hu.mono le_rfl le_rfl hC,summed_canon hp hk hc hu⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
