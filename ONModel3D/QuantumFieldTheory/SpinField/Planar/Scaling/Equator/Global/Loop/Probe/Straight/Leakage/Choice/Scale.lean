module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At doubled aperture index the shorter arm has length exp(z/16 - 2j).
Rounding exp(7j/2) to the next integer leaves room for the logarithmic cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

open UniqueCFT.Geometry.Crown (cut)
open Potential (opening)

theorem opening_length (z : ℝ) (j : ℕ) :
    length (opening z j) = exp (z/16 - (j:ℝ)) := by
  rw [length,opening,rpow_def_of_pos (exp_pos _),log_exp,Window.aperture]
  congr 1
  ring

theorem doubled_length (z : ℝ) (j : ℕ) :
    length (opening z (2*j)) = exp (z/16 - 2*(j:ℝ)) := by
  rw [opening_length,Nat.cast_mul,Nat.cast_ofNat]

theorem length_ratio (z : ℝ) (j : ℕ) :
    length (opening z (2*j))/length (opening z j) = exp (-(j:ℝ)) := by
  rw [doubled_length,opening_length,← exp_sub]
  congr 1
  ring

theorem aperture_power (z : ℝ) (j : ℕ) :
    opening z j ^ (1/32:ℝ) = exp (z/32 - (j:ℝ)/2) := by
  rw [opening,rpow_def_of_pos (exp_pos _),log_exp,Window.aperture]
  congr 1
  ring

structure Mesh (z : ℝ) (j n : ℕ) : Prop where
  sides : 2 ≤ n
  width : length (opening z (2*j)) ∈ Ioc (0:ℝ) 1
  product : 1000 ≤ (n:ℝ) * length (opening z (2*j))
  order : length (opening z (2*j)) ≤ length (opening z j)
  angle : opening z j ≤ cut n
  lower : exp (7*(j:ℝ)/2) ≤ (n:ℝ)
  upper : (n:ℝ) ≤ exp (7*(j:ℝ)/2 + 1)
  logarithm : 1 + log ((n:ℝ) * length (opening z (2*j))) ≤ exp ((j:ℝ)/8)

private theorem absorb_log {u : ℝ} (hu : 1000 ≤ u) :
    2 + 7*u/2 ≤ exp (u/8) := by
  have hp : 0 ≤ u/16 + 1 := by linarith only [hu]
  have hs := pow_le_pow_left₀ hp (add_one_le_exp (u/16)) 2
  rw [← exp_natCast_mul] at hs
  norm_num at hs
  rw [show u/8 = 2*(u/16) by ring]
  linarith only [hs,hu,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u by linarith only [hu])]

theorem mesh (z : ℝ) (n₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ n : ℕ, n₀ ≤ n ∧ Mesh z j n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (max (max (1000:ℝ) n₀) |z|))] with j hj
  obtain ⟨⟨hJ,h₀⟩,hz⟩ := (show (1000 ≤ (j:ℝ) ∧ (n₀:ℝ) ≤ j) ∧ |z| ≤ j from
    ⟨max_le_iff.mp (max_le_iff.mp hj).1,(max_le_iff.mp hj).2⟩)
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  let n := ⌈exp (7*(j:ℝ)/2)⌉₊
  have hl : exp (7*(j:ℝ)/2) ≤ n := Nat.le_ceil _
  have hjn : (j:ℝ) ≤ n := le_trans (by linarith only [hJ,add_one_le_exp (7*(j:ℝ)/2)]) hl
  have hn : 2 ≤ n := by
    exact_mod_cast (show (2:ℝ) ≤ n by linarith only [hJ,hjn])
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : (n:ℝ) ≤ exp (7*(j:ℝ)/2 + 1) := by
    have he : 1 ≤ exp (7*(j:ℝ)/2) := one_le_exp_iff.mpr (by positivity)
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      ((show exp (7*(j:ℝ)/2) + 1 ≤ exp (7*(j:ℝ)/2)*2 by linarith only [he]).trans
        (mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos _).le))
  refine ⟨n,Nat.cast_le.mp (h₀.trans hjn),hn,?_,?_,?_,?_,hl,hu,?_⟩
  · rw [doubled_length]
    exact ⟨exp_pos _,exp_le_one_iff.mpr (by linarith only [hz₂,hJ])⟩
  · rw [doubled_length]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
    rw [← exp_add]
    exact le_trans (by linarith only [hz₁,hJ]) (add_one_le_exp _)
  · rw [doubled_length,opening_length,exp_le_exp]
    linarith only [hJ]
  · rw [UniqueCFT.Geometry.Crown.cut,le_div_iff₀ hn',opening,Window.aperture]
    refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_
    rw [← exp_add,← neg_neg (z - 16*(j:ℝ) + _),exp_neg,inv_eq_one_div]
    have h : 2 ≤ exp (-(z - 16*(j:ℝ) + (7*j/2+1))) :=
      le_trans (by linarith only [hz₂,hJ]) (add_one_le_exp _)
    exact (one_div_le_one_div_of_le zero_lt_two h).trans (by linarith only [pi_gt_three])
  · rw [doubled_length,log_mul hn'.ne' (exp_pos _).ne',log_exp]
    have ht := log_le_log hn' hu
    rw [log_exp] at ht
    exact le_trans (by linarith only [ht,hz₂,hJ]) (absorb_log hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
