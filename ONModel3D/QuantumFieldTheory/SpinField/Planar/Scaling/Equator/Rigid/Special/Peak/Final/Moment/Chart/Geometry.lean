module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Dilute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supply the actual spatial decay and local Hölder constant on a directed real perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Expansion (affine)

namespace Chart

variable {F : Frame} {G : Primitive.Control} {B D d M C a q p l σ K H L t u v ρ m e β : ℝ}
    {j : Site} {f g ω : Point 2 → ℝ} {x c y z : Point 2}
    {S : Shell F.ν B G} {w : Window}

theorem compare_tail (hk : 1 ≤ K) (hL : 1 ≤ L) (hρ : ρ ∈ Ioc (0:ℝ) 1)
    (z c : Point 2) :
    11*K*(amplitude K ρ*tail L c z) + 243*tail L c z ≤ expense K L * decay (z-c) := by
  have hr := amplitude_le (K := K) hρ
  have hp := (tail_mem hL c z).1
  have hu := plain_pos hk
  rw [expense,mul_assoc _ ((8*L^2)^3),add_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (mul_le_mul hr (min_le_right ..) hp.le hu.le)
      (show 0 ≤ 11*K by positivity)).trans_eq (mul_assoc ..).symm)
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))

theorem geometry (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω)
    (d : Range 1 ρ L c x m) (hw : 1 ≤ w.f)
    (ht : t ∈ Icc (0:ℝ) 1) (hg : Test 1 x g)
    (hs : σ ≤ 1/8) :
    Asymmetric.Decay σ (expense K L) c
      (affine (F.source (cut w.f) ω) (tail L c x • g) t) := by
  have hk := h.price.1
  have hh (z : Point 2) := compare_tail hk d.size d.unit z c
  constructor
  · intro z
    simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hf := source h s d w z
    have hv := le_mul_of_one_le_left ((abs_nonneg _).trans hf)
      (by linarith only [hk] : 1 ≤ 11*K)
    exact (add_le_add ((le_abs_self _).trans (hf.trans hv))
      ((le_abs_self _).trans (dilute ht hg d.size))).trans (hh z)

  intro y z hd
  have he := expense_one hk d.size
  have hv := decay_pos (z-c)
  have hi : dist y z^(1/8:ℝ) ≤ dist y z^σ := by
    rcases eq_or_ne y z with rfl|hy
    · rw [dist_self,zero_rpow (by norm_num : (1/8:ℝ) ≠ 0)]
      exact rpow_nonneg le_rfl _
    exact rpow_le_rpow_of_exponent_ge (dist_pos.mpr hy) hd hs
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub]
  refine (abs_add_le ..).trans ((add_le_add (local_price h s d hw hd)
    (gradient (c := c) ht hg d.size hd)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul (hh z) hi (by positivity) (mul_nonneg (zero_le_one.trans he) hv.le)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
