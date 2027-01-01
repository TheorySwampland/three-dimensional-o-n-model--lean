module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison is pointwise on the angular annulus, with a
constant that can depend on its fixed sensor width. -/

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

theorem pointwise (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hm : log (large K) ≤ m)
    (hp : 0 < R) (he : Narrow K n R ε) (hb : b ∈ Ioc 0 ε)
    (hw : WindowBound n) (hd : h ≤ hw.δ)
    (hc : 1 ≤ C) (hs : Split C) (hH : 1 ≤ H) (ht : Modulus H)
    (hE : 0 ≤ E) (hv : Estimate F w (large K) m R E) :
    |value F w t s b n h u x - value F w t s ε n h u x| ≤
      total K C (charge K h H) * E := by
  have hP := total_pos e.high hc (charge_pos e.high hh.1 hH)
  by_cases hn : Lattice.outer t s n x u = 0
  · simp only [value,hn,zero_mul,sub_self,abs_zero]
    exact mul_nonneg hP.le hE
  have hx := hd.trans (Diagonal.active_radius hw (left_ne_zero_of_mul hn)).1
  obtain ⟨d,hD,g,hg,heq⟩ := probe e a hh hx hH ht
  rw [value_eq _ _ _ _ heq,value_eq _ _ _ _ heq,← mul_sub,abs_mul,← Finset.sum_sub_distrib]
  have h₁ := Cap.window_range n (atPoint s x)
  have h₂ := zero_lt_one.trans_le e.speed.1
  have hv' : |Cap.window n (atPoint s x)*(exp t*J s x u)^6*d| ≤ size K^6*charge K h H := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h₁.1 (pow_nonneg h₂.le _)) hD.1.le)]
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) h₁.2).trans
      (pow_le_pow_left₀ h₂.le e.speed.2 6)) hD.2 hD.1.le (by positivity)
  have ht' (i : Fin 3) := mul_le_mul (b_bound e i)
    (read_difference e a hh hm hp he hb hn hc hs hg hv i) (abs_nonneg _)
    (show 0 ≤ 2*K^2 by positivity)
  have h₃ := (abs_nonneg _).trans hv'
  refine (mul_le_mul hv' ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum (g := fun _ => 2*K^2*(4*C*E)) (fun i _ => ?_))) (abs_nonneg _) h₃).trans_eq ?_
  · rw [← mul_sub,abs_mul]
    exact ht' i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
