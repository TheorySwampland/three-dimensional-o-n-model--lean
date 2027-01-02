module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Cancel the volume growth before taking coefficients, retaining the factor at each lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {l : ℕ} {H K : ℝ}
namespace Route
variable (h : Route S d n)
    (ho : Rated S d (h.panel n) O l K H)

variable {B R e : ℝ} (he : d.Paid K H e) (hb : 0 ≤ B)

include ho he hb

theorem scaled {f : (h.panel 0).I → Direction} (hr : 0 ≤ R)
    (hm : m+n ≤ d.m) (hf : (h.panel 0).Tracked S d m X f)
    (hz : (h.panel 0).charge.mass d.k d.r f ≤ z) :
    testNorm l d.r (C (volume B R n)*S.law.law (O*S.transfer 0 n X)) ≤
      R^3 * d.top K z e * d.rate B^n := by
  have ha := h.pairing ho (Nat.zero_le n) (by simpa only [Nat.sub_zero] using hm) hf hz
  rw [Nat.sub_zero] at ha
  have hv : volume B R n = R^3*B^(3*n) := by
    rw [volume,mul_pow,← pow_mul,Nat.mul_comm n]
  rw [test_scale,hv,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (ha.trans (he.close ho.local_nonneg (by omega) z))
    (by positivity : 0 ≤ R^3*B^(3*n))).trans_eq ?_
  rw [mul_assoc,d.scale_mul,mul_assoc]

theorem term (hn : n ≤ d.m) (hi : i < n) (b : κ) :
    testNorm l d.r (S.term B O i n b) ≤ d.cut K e * d.rate B^(n-i) := by
  have ha := h.bridge ho hn hi b
  have hc := he.close ho.local_nonneg (show n-(i+1) ≤ d.m by omega) d.u.M
  have ht := ha.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 5)) (Nat.cast_nonneg _))
  rw [d.cut_mul K e hi] at ht
  rw [System.term,test_scale,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B^(3*(n-i)))).trans_eq
    (d.scale_mul B (n-i) _)

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
