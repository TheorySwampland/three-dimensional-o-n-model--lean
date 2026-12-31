module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the bare price on a compact annulus, and the
vacuum-subtracted charge of the shrinking wall in its interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Optics (window)
open Expansion (affine response curve Schedule)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Primitive (Control)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H U J : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ} {g : Control}

theorem vacuum_price {b : ℝ} (hb : 0 < b) (hy : b ≤ ‖y‖) (U : ℝ) :
    |vacuum U y| ≤ U^2 * b^(-(6:ℝ)) := by
  have he := hy.trans (Collision.norm_le_radius _)
  have hp := hb.trans_le he
  rw [vacuum,abs_of_nonneg (by positivity),div_eq_mul_inv,rpow_neg hb.le]
  rw [show b^(6:ℝ) = b^(6:ℕ) by norm_cast]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hb 6)
    (pow_le_pow_left₀ hb.le he 6)) (sq_nonneg _)

theorem vacuum_scale (S : Frame.Shell ν B g) (hy : y ≠ 0) (hy' : ‖y‖ ≤ 2) :
    ‖y‖^(-5+S.η) ≤ width S y ^ (-5+S.σ/2) := by
  have hh := width_small S hy'
  refine (rpow_le_rpow_of_nonpos (width_pos S hy) hh.2.1 ?_).trans
    (rpow_le_rpow_of_exponent_ge (width_pos S hy) hh.2.2 ?_)
  · linarith only [S.small.2]
  linarith only [S.reserve,S.holder.1]

def inner (S : Frame.Shell ν B g) := S.μ/2 * (1/8 / S.W)

theorem inner_pos (S : Frame.Shell ν B g) : 0 < inner S :=
  mul_pos (half_pos S.fraction.1) (div_pos (by norm_num) (by linarith only [S.wide.2]))

theorem outside (S : Frame.Shell ν B g) (hy : 1/8 ≤ S.W*‖y‖) :
    inner S ≤ width S y := by
  unfold inner width
  refine mul_le_mul_of_nonneg_left ?_ (half_pos S.fraction.1).le
  exact (div_le_iff₀ (by linarith only [S.wide.2] : 0 < S.W)).mpr (hy.trans_eq (mul_comm S.W ‖y‖))

theorem anti (Q : Schedule ν B) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    Q.charge b ≤ Q.charge a := by
  have he := Q.full_nonneg
  have hn := Q.separate
  have ht := ha.trans_le hb
  have hh := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos ha hb (by norm_num : -(4:ℝ) ≤ 0)) he
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh hn) hh (by positivity) (by positivity)

def reserve (H : ℝ) := 2*H + exp (2*H)

theorem local_bound (S : Frame.Shell ν (2*B) g)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hc : Near.Bound S 1 J U A φ)
    (hB : 0 < B) (hf : Input B H f L y) (hy : y ≠ 0)
    (h : S.W*‖y‖ ≤ 1/8) {t : ℝ} (ht : |t| ≤ 1/2) :
    |curve A φ f f L y t - vacuum U y| ≤ J * reserve H ^ 2 * ‖y‖^(-5+S.η) := by
  have he := Expansion.half_mem ht
  have hh : 2*H ≤ reserve H := le_add_of_nonneg_right (exp_pos _).le
  have hi := hf.smooth
  refine hc _ (by linarith only [hf.size,hh]) _ _ (hf.full hB he)
    (fun z => ⟨(hf.field he z).1,(hf.field he z).2.trans
      (mul_le_of_le_one_right (by positivity) (Decay.unit _))⟩)
    (hi.add (hi.const_smul (t/2))) hf.continuous ?_ ?_ y hy h
  · intro z hz q hq
    have hm := S.fraction.2
    rw [Frame.Shell.δ] at hm
    have hσ : S.σ ∈ Ioc (0:ℝ) 1 := ⟨S.holder.1,by linarith only [S.reserve,S.small.2]⟩
    exact (hf.holder hσ he (p := 0) (by simp) (by rwa [dist_zero_right])
      (show dist q z ≤ 1 by linarith only [hm,hq])).trans
      (mul_le_mul_of_nonneg_right hh (rpow_nonneg dist_nonneg _))
  intro z hz
  rw [mul_one]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf.length _ (by linarith only [hz]))
    (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) hf.large))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
