module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Every active position remains in the visit. Its endpoint coefficient costs only a fixed power of the truncation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Trial (Length)

variable {M p e R : ℝ} {ω' : Point 2 → ℝ}
variable (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m) (he : ∀ y, |ω' y - ω y| ≤ 1)
include s d he

theorem length_range (hy : ‖y‖ ≤ 4*exp e) (hm : m ≤ e) (hp : 5 ≤ e) :
    |ω' y| ≤ 6*e := by
  have hx := (s.length_bound d y).2
  rw [lengths] at hx
  have hc := (log_le_iff_le_exp (depth_pos c)).mp d.center
  have h₀ : depth (y-c) ≤ 6*exp e := by
    have h₁ := hc.trans (exp_le_exp.mpr hm)
    unfold depth at h₁ ⊢
    linarith only [h₁,hy,norm_sub_le y c,exp_pos e]
  have hu := log_le_log (depth_pos _) h₀
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hu

  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
  have hh := abs_add_le (ω' y-ω y) (ω y)
  rw [sub_add_cancel] at hh
  linarith only [d.narrow,hm,hp,hx,hu,hl,he y,hh]

theorem lengths_bound (hp : p ∈ Icc (0:ℝ) 1) (hm : 5 ≤ m)
    (hr : m ≤ e) (hu : w.L ≤ exp e) (hM : 12*e ≤ M)
    (hR : exp 5 ≤ R) (hc : depth c ≤ R) (hρ : ρ^(-p) ≤ R) :
    Length F w ω' M p R := by
  constructor
  intro j hj hv
  have h₁ := length_range s d he (hj.trans (mul_le_mul_of_nonneg_left hu
    (by norm_num))) hr (hm.trans hr)
  refine ⟨by linarith only [h₁,hM],?_⟩
  have h₀ := (exp_pos _).trans_le hR
  have h₂ := (le_log_iff_exp_le h₀).mpr hR
  have h₄ := (s.length_bound d (F.position j)).2
  rw [lengths] at h₄
  have h₅ := log_le_log (rpow_pos_of_pos d.unit.1 _) hρ
  rw [log_rpow d.unit.1] at h₅
  have h₆ : depth (F.position j-c) ≤ 6*R := by
    unfold depth at hc ⊢
    linarith only [hc,hv,norm_sub_le (F.position j) c,h₀]
  have h₇ := log_le_log (depth_pos _) h₆
  rw [log_mul (by norm_num) h₀.ne'] at h₇
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
  have hh := abs_add_le (ω' (F.position j)-ω (F.position j)) (ω (F.position j))
  rw [sub_add_cancel] at hh
  have h₈ : p*|ω' (F.position j)| ≤ p*(-log ρ) + (2+2*(5+log R)) := by
    have hi : |ω' (F.position j)| ≤ -log ρ + (2+2*(5+log R)) := by
      linarith only [h₄,h₇,hl,he (F.position j),hh]
    refine (mul_le_mul_of_nonneg_left hi hp.1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by linarith only [h₂]) hp.2)
  rw [← exp_log h₀,← exp_mul_natCast,exp_le_exp]
  push_cast
  linarith only [h₂,h₅,h₈]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
