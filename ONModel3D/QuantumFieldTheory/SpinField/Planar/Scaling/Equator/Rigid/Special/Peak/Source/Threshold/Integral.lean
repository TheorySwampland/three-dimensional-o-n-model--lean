module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed-window price integrates over a compact angular annulus
and the unit interval of motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)
open Final.Raw.Profile (span)
variable {ω g : Point 2 → ℝ} {m d α H E : ℝ}

variable {V : ℝ}

def volumeCost (K : ℝ) := 1+volume.real (closedBall (0:Point 2) K)

theorem volume_pos (K : ℝ) : 0 < volumeCost K := by
  unfold volumeCost
  positivity

theorem angular (e : Circle K s n)
    (hf : Continuous (value F w t s b n h u))
    (hg : Continuous (value F w t s ε n h u))
    (hE : 0 ≤ E)
    (he : ∀ x : Point 2, ‖x‖ ∈ Icc K⁻¹ K →
      |value F w t s b n h u x - value F w t s ε n h u x| ≤ E) :
    |(∫ x, value F w t s b n h u x) - ∫ x, value F w t s ε n h u x| ≤
      E * volumeCost K := by
  let f := fun x => value F w t s b n h u x - value F w t s ε n h u x
  have hp := zero_lt_one.trans_le e.high
  have hl (x : Point 2) (hx : f x ≠ 0) : ‖x‖ ∈ Icc K⁻¹ K := by
    have h₁ : Cap.window n (atPoint s x) ≠ 0 := fun hh =>
      hx (by simp only [f,value,Lattice.outer,hh,zero_mul,sub_self])
    obtain ⟨h₂,h₃⟩ := e.support _ h₁
    exact ⟨by linarith only [h₂,inv_pos.mpr hp],by linarith only [h₃,hp]⟩
  have hz (x : Point 2) (hx : x ∉ closedBall (0:Point 2) K) : f x = 0 :=
    not_ne_iff.mp fun ha => hx (by simpa only [mem_closedBall,dist_zero_right] using (hl x ha).2)
  rw [← integral_sub (integrable e hf) (integrable e hg),← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const (C := E) measure_closedBall_lt_top ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hE)
  intro x _
  by_cases hx : f x = 0
  · rw [hx,norm_zero]
    exact hE
  rw [Real.norm_eq_abs]
  exact he x (hl x hx)

theorem integral (e : Circle K s n) (a : Side K A) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hm : log (large K) ≤ m)
    (hp : 0 < R) (he : Narrow K n R ε) (hb : b ∈ Ioc 0 ε)
    (hw : WindowBound n) (hd : h ≤ hw.δ)
    (hc : 1 ≤ C) (hs : Split C) (hH : 1 ≤ H) (hf : Modulus H)
    (hE : 0 ≤ E) (hv : Estimate F w (large K) m R E) (hF : Ready F w) :
    |Lattice.probe F w t s b n h - Lattice.probe F w t s ε n h| ≤
      total K C (charge K h H) * E * volumeCost K := by
  have hP := total_pos e.high hc (charge_pos e.high hh.1 hH)
  have h₁ := zero_lt_one.trans_le e.high
  obtain ⟨V,_,hV⟩ := amplitudes n e.high a
  refine hF.probe t ((inv_pos.mpr h₁).trans_le e.curve.1) hw ⟨hh.1,hd⟩ ⟨hh.1,hd⟩
    b ε (mul_nonneg (mul_nonneg hP.le hE) (volume_pos _).le) ?_
  intro u hu
  refine angular e (spatial hF hw a hV e ht hu hb.1 hh hd)
    (spatial hF hw a hV e ht hu (hb.1.trans_le hb.2) hh hd) (mul_nonneg hP.le hE) ?_
  intro x hx
  exact pointwise ⟨e.high,ht,e.curve,hu,hx⟩ a hh hm hp he hb hw hd hc hs hH hf hE hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
