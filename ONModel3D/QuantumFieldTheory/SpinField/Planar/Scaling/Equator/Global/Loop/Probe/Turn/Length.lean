module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Actual

/-! Pass to the measured omission at a fixed short-arc index. The
length of the straight arm is chosen before the index and stays fixed
as both sampled coordinates vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {N L R d r a w M T : ℝ} {S : Finset Sweep.Site → ℝ} {n : ℕ}

theorem short_end {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 (π/2))) (hn : 0 < n) :
    short n f ≤ angleWidth * f (2*Loop.arc n) := by
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have he : 2*Loop.arc n ≤ π/2 := by linarith only [h₂,h₃,angleWidth_pos]
  have ha : Loop.arc n ≤ 2*Loop.arc n := by linarith only [h₁]
  have hc := hf.mono (Icc_subset_Icc h₁.le he)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ha
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le ha] : MonotoneOn f (uIcc _ _)))
    (intervalIntegrable_const (c := f (2*Loop.arc n)))
    (fun x hx => hc hx ⟨ha,le_rfl⟩ hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 2*Loop.arc n-Loop.arc n = Loop.arc n by ring] at hi
  exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)).trans_eq
    (by rw [← mul_assoc,Lattice.width hn])

theorem omitted_le (hs : StripEntropy S M) (h : Gap (R+r) r)
    (hN : 0 < N) (hr : N ≤ r) (hd : R+r ≤ 3*r)
    (ha : 0 < a) (ha' : a ≤ π/2) (hw : 2*L/r ≤ w)
    (j : ℕ) (hl : 2*(R+r)*(2*Loop.arc (j+5)) ≤ L) :
    omitted S R r a j ≤ 48 * angleWidth * price S N L a w r := by
  have hn : 0 < j+5 := by omega
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have hb : 2*Loop.arc (j+5) ∈ Icc 0 (π/2) :=
    ⟨by linarith only [h₁],by linarith only [h₂,h₃,angleWidth_pos]⟩
  have hh : a ≤ π-a := by linarith only [ha']
  have he := short_end (band_mono h hs ha.le (sub_le_self π ha.le) hh) hn
  have ht := mul_nonneg angleWidth_pos.le (band_nonneg h hs ha.le (sub_le_self π ha.le) hh hb)
  have hp := actual hs h hN hr hb hl ha ha' hw
  have hp' : 0 < r := h.pos
  have hq : 0 < R+r := h.large
  apply (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 16*((R+r)*r))).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd hp'.le) (by norm_num : (0:ℝ) ≤ 16)) ht).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) angleWidth_pos.le))

def length (s w : ℝ) := w * exp s / 2

theorem length_pos (s : ℝ) (hw : 0 < w) : 0 < length s w := by unfold length; positivity

theorem length_ratio (s w : ℝ) : length s w / exp s = w/2 := by
  rw [length,div_right_comm,mul_div_cancel_right₀ _ (exp_pos _).ne']

theorem length_le {s : ℝ} (hw : 0 ≤ w) (hr : exp s ≤ r) :
    2*length s w/r ≤ w := by
  rw [div_le_iff₀ ((exp_pos s).trans_le hr),length,mul_div_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_left hr hw

theorem length_ge {s : ℝ} (hd : d ≤ 3*r) (hr : r ≤ exp (s+T))
    (hn : 0 < n) (hw : 24*exp T*Loop.arc n ≤ w) :
    2*d*(2*Loop.arc n) ≤ length s w := by
  rw [exp_add] at hr
  have hu : d ≤ 3*(exp s*exp T) := hd.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hm := mul_le_mul_of_nonneg_right hu (Lattice.angle_pos hn).le
  rw [length]
  linarith only [hm,mul_le_mul_of_nonneg_right hw (exp_pos s).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end
