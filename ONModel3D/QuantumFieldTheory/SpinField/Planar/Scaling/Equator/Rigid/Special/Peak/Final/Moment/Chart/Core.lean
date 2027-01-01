module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Floor
import Mathlib.Tactic.Linarith

/-! Choose the driven endpoint and include its full screening ball in the original cutoff. -/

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

theorem core (h : Optics.Constants F.ν K) (s : Shape 1 1 L c ω)
    (d : Range 1 1 L c x m) (hm : 1 ≤ m) (hw : exp (50*m) ≤ w.f)
    {p : Point 2} (hp : p = 0 ∨ p = x) (hc : ‖p-c‖ ≤ 5*L)
    (hy : dist y p ≤ min L (depth x)/4) :
    floor K ≤ F.source (cut w.f) ω y := by
  have hi := one_le_exp (by linarith only [hm] : 0 ≤ 50*m)
  have hL := (min_le_left L (depth x))
  have hX := (min_le_right L (depth x))
  have hx : depth x ≤ exp m := (log_le_iff_le_exp (depth_pos _)).mp d.support
  have ht : 2*exp m ≤ exp (50*m) := by
    have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    exact (mul_le_mul_of_nonneg_right h₂ (exp_pos m).le).trans
      (by rw [← exp_add,exp_le_exp]; linarith only [hm])
  have hP : ‖p‖ ≤ depth x := by
    rcases hp with rfl|rfl
    · rw [norm_zero]
      exact (depth_pos _).le
    exact le_add_of_nonneg_left zero_le_one
  have hY : ‖y‖ ≤ w.f := by
    rw [dist_eq_norm] at hy
    linarith only [norm_le_norm_sub_add y p,hP,hy,hX,hx,ht,hw,exp_pos m]
  refine field_floor h.price s d.size (hi.trans hw) hY ?_
  rw [← dist_eq_norm] at hc ⊢
  linarith only [dist_triangle y p c,hy,hL,hc,d.size]

theorem core_at (h : Optics.Constants F.ν K) (s : Shape 1 1 L c ω)
    (d : Range 1 1 L c x m) (hm : 1 ≤ m) (hw : exp (50*m) ≤ w.f)
    (hc : min ‖c‖ ‖x-c‖ ≤ 5*L)
    (hy : dist y (if ‖c‖ ≤ 5*L then 0 else x) ≤ min L (depth x)/4) :
    floor K ≤ F.source (cut w.f) ω y := by
  split at hy
  · rename_i hu
    exact core h s d hm hw (Or.inl rfl) (by simpa only [zero_sub,norm_neg] using hu) hy
  rename_i hu
  exact core h s d hm hw (Or.inr rfl) ((min_le_iff.mp hc).resolve_left hu) hy

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
