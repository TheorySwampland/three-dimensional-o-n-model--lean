module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform magnetic estimate and a local Hölder modulus linear in the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

theorem positive (hν : IsFreeBoundaryState betaChi F.ν) (hb : scalePrice F.ν K)
    (hs : 0 < σ) (hw : 1 ≤ w.f) :
    PositiveSource (Single.field F w 0 σ 0) K := by
  have hi : Continuous (fun x => Single.length 0 σ 0 x) := by
    rw [show (fun x => Single.length 0 σ 0 x) = Source.Motion.lengthLog 0 σ 0 0 by
      funext x
      have h₀ : Source.quadratic 0 = 0 := by simp [Source.Motion.quadratic_dot]
      have hu : Source.Motion.U σ 0 0 = 1 := by
        simp [Source.Motion.U,D,Source.Motion.Q,h₀]
      simp only [Single.length,Source.Motion.lengthLog,hu,log_one,add_zero,mul_one,smul_zero,exp_neg]]
    exact (Source.Lattice.length_smooth _ hs.le _ _).continuous
  have hc : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Source.Insertion.gain_hasDerivAt_exp hν F.t t).continuousAt
  have he : Single.window w 0 = cut w.f := by ext; simp [Single.window]
  have hm : Continuous (Single.field F w 0 σ 0) := by
    rw [Single.field,he]
    exact (Equator.Quiet.Profile.Insertion.cut_smooth _).continuous.mul (hc.comp hi)
  have hh : HasCompactSupport (Single.field F w 0 σ 0) := by
    rw [Single.field,he]
    exact (Equator.Quiet.Profile.Insertion.cut_compact (zero_lt_one.trans_le hw)).mul_right
  refine ⟨⟨hm.integrable_of_hasCompactSupport hh,hh⟩,fun x => ?_⟩
  have hf := value_source hb hs w x
  exact ⟨hf.1,hf.2.trans (mul_le_of_le_one_right (zero_le_one.trans hb.1)
    (rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (mul_nonneg hs.le (Source.quadratic_nonneg x))) (by norm_num)))⟩

theorem gain_change (hν : IsFreeBoundaryState betaChi ν) (hb : scalePrice ν K)
    (hc : ∀ t, |codim ν t| ≤ H) (ha : 0 ≤ a) (t : ℝ) :
    |gain ν t (exp a) - gain ν t (exp 0)| ≤ H*K*a := by
  have hi := (abs_nonneg _).trans (hc 0)
  have he (s : ℝ) (hs : s ∈ Icc 0 a) :
      ‖-codim ν (t+s) * gain ν t (exp s)‖ ≤ H*K := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos s))]
    exact mul_le_mul (hc _) ((amplitude_bound hb hs.1 t).trans
      (mul_le_of_le_one_right (zero_le_one.trans hb.1)
        (rpow_le_one_of_one_le_of_nonpos (one_le_exp hs.1) (by norm_num))))
      (gain_pos (exp_pos _)).le hi
  have hm := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (Source.Insertion.gain_hasDerivAt_exp hν t s).hasDerivWithinAt)
    he (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ha] using hm

theorem regular (hν : IsFreeBoundaryState betaChi F.ν) (hb : scalePrice F.ν K)
    (hc : ∀ t, |codim F.ν t| ≤ H) (hs : 0 < σ) (hw : 1 ≤ w.f) (hα : α ≤ 2)
    (hd : 34*b ≤ 1) :
    Source.Cloud.Regular (Single.field F w 0 σ 0) (F.position 0) α (H*K*σ) b := by
  rw [Frame.position_zero]
  intro y hy
  rw [dist_zero_right] at hy ⊢
  have ht := hy.trans hd
  have hu := zero_lt_one.trans_le hw
  have h₀ : 0 ≤ Single.length 0 σ 0 y := by
    rw [length_zero]
    exact log_nonneg (le_add_of_nonneg_right (Q_nonneg hs.le y))
  have he : Single.length 0 σ 0 y ≤ σ * ‖y‖^α := by
    rw [length_zero]
    have hi := Real.log_le_sub_one_of_pos (D_pos hs.le y)
    rw [D,Source.Motion.Q,add_sub_cancel_left] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left ((Source.Motion.quadratic_norm y).trans ?_) hs.le)
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_ge_of_imp
      (norm_nonneg y) ht (show α ≤ ((2:ℕ):ℝ) by norm_num; exact hα)
      (fun _ h => by norm_num at h)
  have hp := (abs_nonneg _).trans (hc 0)
  simp only [Single.field,Frame.source,Single.window,add_zero,cut_one hu (ht.trans hw),
    cut_one hu (show ‖(0:Point 2)‖ ≤ w.f by simpa using hu.le),one_mul,zero_length]
  rw [mul_assoc (H*K)]
  exact (gain_change hν hb hc h₀ F.t).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hp (zero_le_one.trans hb.1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
