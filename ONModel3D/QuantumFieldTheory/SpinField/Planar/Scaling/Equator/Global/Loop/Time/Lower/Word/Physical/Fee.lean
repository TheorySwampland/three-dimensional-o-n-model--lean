module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Physical.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Repeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A long-block test under power growth

For fixed pulse parameters, first send the repetition count to infinity.
The terminal error decays on even dyadic blocks even when the transverse
arm price grows as a small power in either direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Filter Real Set
open Window.Pulse
open Window.Pulse.Layer
open scoped Topology

open UniqueCFT.Entropy.PulseWord

private theorem tail_bound {D h B : ℝ} (hD : 0 ≤ D) (hh : 0 < h) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => B / (4*h*2^n) * (3/2:ℝ)^(stop D (4*h*2^n)+1))
      atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := stop_le hD h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul (B * (3/2:ℝ)^(j+1) / (4*h))
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
    (Nat.succ_le_succ (hj n))) (by positivity)).trans_eq ?_
  change B / (4*h*2^n) * (3/2:ℝ)^(n+(j+1)) = _
  rw [pow_add (3/2:ℝ) n (j+1), show (3/4:ℝ)^n = (3/2:ℝ)^n / 2^n by rw [← div_pow]; congr 1; norm_num]
  field_simp

/-- The same real exponent and constant control every transverse dyadic width. -/
theorem cap {I : Path → ℝ} {G : ℝ → ℝ} {h ε z C α A : ℝ}
    (hr : Retreat I G h ε z C) (ha : α ∈ Ioo (0:ℝ) (1/64)) (hh : 0 < h)
    (hε : ε ∈ Ioo (0:ℝ) (1/8)) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hg : ∀ j : ℤ, G (2*2^j) ≤ A * ((2*2^j)^α + (2*2^j)^(-α))) :
    Cap I h (-z+32*C*A*ε^((1-α)/2)) := by
  apply cap_of_blocks hh
  intro δ hδ
  have he := hε.1
  have hδ' : 0 < δ / 3 := by positivity
  obtain ⟨D,hD,hret⟩ := hr (δ/3) hδ'
  obtain ⟨m,hm,hl⟩ := choose_width he (by linarith only [hε.2])
  have ht := (tail_bound (B := 32 * (A * (√ε)^(-α) / √ε)) hD hh (by positivity)).const_mul C
  rw [mul_zero] at ht
  have ht' := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
    (show 0 < 4 * h by positivity)
  obtain ⟨j,hj,hj',hj''⟩ := ((eventually_gt_atTop 0).and
    ((ht'.eventually_ge_atTop 2).and (ht.eventually_lt_const hδ'))).exists
  let n := (2:ℕ)^j
  have hn : 0 < n := pow_pos (by decide) _
  have hev : Even n := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hj.ne'
  have hT : 2 ≤ 4 * h * n := by simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using hj'
  obtain ⟨k,hk,hrate⟩ :=
    ((eventually_gt_atTop 0).and (hret n hn hev hT m hm (δ/3) hδ')).exists
  refine ⟨n,hn,k,hk,?_⟩
  have hfee := Fee.bound ha hε (show 0 < 4 * h * n by positivity) hA hg hm hl
    (stop D (4 * h * n))
  have hen : (n:ℝ) = 2 ^ j := by simp [n]
  rw [← hen] at hj''
  rw [mul_right_comm 4 (n:ℝ) h]
  change rate I h n k ≤ _
  linarith only [hrate,mul_le_mul_of_nonneg_left hfee hC,hj'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
