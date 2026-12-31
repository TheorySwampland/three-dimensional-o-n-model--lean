module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb both polynomial logarithmic losses into the gap above
linear decay. The starting scale for exterior preparations is
twice the logarithm of the inverse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay

open Real Filter
open scoped Topology

variable {s q a C A B : ℝ} {n : ℕ}

theorem power (ha : 0 < a) : Tendsto (fun s : ℝ => s^a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_rpow ha.ne'] using (continuous_rpow_const ha.le).continuousWithinAt
    (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto

theorem poly (ha : 0 < a) (hn : 0 < n) (A B : ℝ) :
    Tendsto (fun s : ℝ => (A+B*log s)^n * s^a) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := (((power (div_pos ha hp)).const_mul A).add
    ((tendsto_log_mul_rpow_nhdsGT_zero (div_pos ha hp)).const_mul B)).pow n
  rw [mul_zero,mul_zero,add_zero,zero_pow hn.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [← mul_assoc B,← add_mul,mul_pow,← rpow_mul_natCast hs.le,div_mul_cancel₀ _ hp.ne']

def level (s : ℝ) := -(2*log s)

theorem tends : Tendsto level (𝓝[>] 0) atTop := by
  refine tendsto_neg_atBot_atTop.comp ?_
  exact tendsto_log_nhdsGT_zero.const_mul_atBot two_pos

theorem small (hs : 0 < s) : exp (-level s) = s^2 := by
  rw [level,neg_neg,two_mul,exp_add,exp_log hs,sq]

theorem arm (ha : 0 < a) (A : ℝ) :
    Tendsto (fun s => (Piece.amount A s + 8)*s^a) (𝓝[>] 0) (𝓝 0) := by
  have h := ((poly ha (show 0 < 30 by decide) 1 (-12)).const_mul A).add ((power ha).const_mul 8)
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with s hs hu
  change 0 < s at hs
  rw [Piece.amount,log_pow,Nat.cast_ofNat,abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (log_nonpos hs.le (le_of_lt hu))),add_mul,
    neg_mul,mul_assoc]

theorem degree (ha : 0 < a) :
    Tendsto (fun s => Blend.loss (5*level s) 31*s^a) (𝓝[>] 0) (𝓝 0) := by
  have h := (poly ha (show 0 < 31 by decide) 0 (-40)).add
    ((power ha).const_mul ((Nat.factorial 31):ℝ))
  rw [mul_zero,add_zero] at h
  refine h.congr fun s => ?_
  rw [Blend.loss,add_mul,level,zero_add,show 4*(5* -(2*log s)) = -40*log s by ring]

theorem price (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 1 < q) (hq' : q ≤ 2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Transfer.error (Piece.amount A s + 8) 31 (level s) (B*s^q) ≤
      Dyadic.cost (1024*(B+1)) ((q-1)/2) s := by
  let a := (q-1)/4
  have ha : 0 < a := by unfold a; linarith only [hq]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    (arm ha A).eventually_le_const zero_lt_one,(degree ha).eventually_le_const zero_lt_one,
    tends.eventually (eventually_ge_atTop 1)] with s hs hu hl hm hk
  change 0 < s at hs
  have hh : 0 < Blend.loss (5*level s) 31 := Blend.loss_pos (by linarith only [hk]) _
  have hp : 0 ≤ Piece.amount A s + 8 := by unfold Piece.amount; positivity
  have ht : s^2 ≤ s^q := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge hs (le_of_lt hu) hq'
  rw [Transfer.error,small hs,Dyadic.cost]
  calc
    _ ≤ 1024*(Piece.amount A s + 8)*Blend.loss (5*level s) 31*((B+1)*s^q) :=
      mul_le_mul_of_nonneg_left (by rw [add_mul,one_mul]; exact add_le_add le_rfl ht) (by positivity)
    _ = ((Piece.amount A s + 8)*s^a)*(Blend.loss (5*level s) 31*s^a)*
        (1024*(B+1)*s^((q-1)/2)*s) := by
      have he : s^q = s^a*s^a*s^((q-1)/2)*s := by
        rw [← rpow_add hs,← rpow_add hs,← rpow_add_one hs.ne']
        exact congrArg (fun r : ℝ => s^r) (by unfold a; ring)
      rw [he]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (by positivity) hl).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Decay
