module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the actual inverse and measured column before discarding the output of a finite arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

theorem paid (hp : d.Paid 1 0 e) (ht : i ≤ d.m) (z : ℝ) :
    d.total z i ≤ d.top 1 z e*d.a.r^i := by
  simpa only [one_mul,mul_zero,zero_mul,add_zero] using hp.close zero_le_one ht z

theorem first (hp : d.Paid 1 0 e) (hn : n ≤ d.m) (hz : 0 ≤ z)
    (hb : 0 ≤ B) (hr : 0 ≤ R) (hu : d.rate B ≤ 1) :
    volume B R n * d.total z n ≤ R^3*d.top 1 z e := by
  have hv : volume B R n = R^3*B^(3*n) := by
    rw [volume,mul_pow,← pow_mul,Nat.mul_comm n]
  have ht : 0 ≤ d.top 1 z e := by
    have ha := d.a.merge
    have he := hp.nonneg
    unfold Fee.top
    positivity
  have hd : 0 ≤ d.rate B := mul_nonneg (by positivity) d.a.pos.le
  rw [hv,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (paid hp hn z)
    (by positivity : 0 ≤ B^(3*n))).trans ?_) (by positivity)
  rw [d.scale_mul]
  exact mul_le_of_le_one_right ht (pow_le_one₀ hd hu)

variable (h : Route S d n)

include h in
theorem gain (hi : i < n) (a : κ) (hb : 1 ≤ B) (hr : 1 ≤ R)
    (hX : ∀ b, testNorm d.k d.r (S.column B R X i b) ≤ M) :
    volume B R i * testNorm d.k d.r (S.gain i a X) ≤ Fintype.card κ*(5*M) := by
  have hv : 0 ≤ volume B R i := by unfold volume; positivity
  rw [System.gain_apply,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (mul_le_mul_of_nonneg_left (map_sum_le_sum ..) hv).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hy := hX b
  rw [System.column,test_scale,abs_of_nonneg hv] at hy
  refine (mul_le_mul_of_nonneg_left (map_mul_le_mul ..) hv).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul ((h.stage i hi).inverse a b) hy (mul_nonneg hv (apply_nonneg ..))
    (by norm_num)

theorem correction_price (hp : d.Paid 1 0 e) (hn : n ≤ d.m) (hi : i < n)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : d.rate B ≤ 1) (hM : 0 ≤ M)
    {x y : ℝ} (hx : volume B R i*x ≤ Fintype.card κ*(5*M)) (hx' : 0 ≤ x)
    (hy : y ≤ d.total d.u.M (n-(i+1))) :
    volume B R n * (x*y) ≤ d.cut 1 e*M := by
  have ht := hy.trans (paid hp (show n-(i+1) ≤ d.m by omega) d.u.M)
  have hd : 0 ≤ d.rate B := mul_nonneg (by positivity) d.a.pos.le
  have hv : 0 ≤ volume B R i := by unfold volume; positivity
  have hc : 0 ≤ d.cut 1 e := by
    have hm := d.u.first
    have he := hp.nonneg
    have ha := d.a.merge
    have hr' := d.a.pos
    unfold Fee.cut Fee.top
    positivity
  have ht' : 0 ≤ d.top 1 d.u.M e*d.a.r^(n-(i+1)) := by
    have hm := d.u.first
    have he := hp.nonneg
    have ha := d.a.merge
    have hr' := d.a.pos
    unfold Fee.top
    positivity
  rw [volume_ratio B R hi.le, mul_assoc, ← mul_assoc (volume B R i)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (mul_nonneg hv hx'))
    (by positivity : 0 ≤ B^(3*(n-i)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx ht')
    (by positivity : 0 ≤ B^(3*(n-i)))).trans ?_
  have he := d.cut_mul 1 e hi
  calc
    _ = B^(3*(n-i))*(d.cut 1 e*d.a.r^(n-i))*M := by rw [← he]; ring
    _ ≤ _ := by
      rw [d.scale_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hc (pow_le_one₀ hd hu)) hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
