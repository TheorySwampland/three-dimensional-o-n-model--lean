module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Factor the marked response into the optical driver
and the compensated point leg. Keep the driver estimates also
at the origin, where the derivative has a separate mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

def leg (F : Frame) (w : Window) (t s : ℝ) (c : Point 2) :=
  Single.kernel F w.u (Single.window w c) (Single.length t s c)

def optical (F : Frame) (w : Window) (t s : ℝ) (c : Point 2) :=
  drive F (Single.field F w t s c) (Single.length t s c)

theorem factor (F : Frame) (w : Window) (t s : ℝ) (c y : Point 2) :
    leg F w t s c y = optical F w t s c y * Single.point F w t s c y := rfl

theorem difference {a b c d K L M N : ℝ} (h₁ : |a| ≤ K) (h₂ : |b-d| ≤ L)
    (h₃ : |a-c| ≤ M) (h₄ : |d| ≤ N) :
    |a*b-c*d| ≤ K*L + M*N := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁))
    (mul_le_mul h₃ h₄ (abs_nonneg _) ((abs_nonneg _).trans h₃))

structure Inputs (F : Frame) (w : Window) (t s E B G : ℝ) : Prop where
  constant : Optics.Constants F.ν B
  radius : 1 ≤ w.f
  range : Optics.Range E s
  time : t ∈ Icc (0:ℝ) 1
  charge : Single.Bound F w t s E G

namespace Inputs

variable (i : Inputs F w t s E B G)
include i

theorem at_center (hc : ‖c‖ ≤ E) : Optics.At E s t c :=
  ⟨i.range,i.time.1,(exp_le_exp.mpr i.time.2).trans (le_mul_of_one_le_right
    (exp_pos _).le (one_le_pow₀ i.range.one)),hc⟩

theorem drive_decay (hc : ‖c‖ ≤ E) (y : Point 2) :
    |optical F w t s c y| ≤ B * (Optics.amplitude B E * chartDecay y) := by
  rw [optical,drive,abs_mul,abs_neg]
  exact mul_le_mul (i.constant.slope _) ((i.at_center hc).decay i.constant w c y)
    (abs_nonneg _) (zero_le_one.trans i.constant.price.1)

theorem drive_value (hc : ‖c‖ ≤ E) (y : Point 2) :
    |optical F w t s c y| ≤ B * Optics.variation B E := by
  rw [optical,drive,abs_mul,abs_neg]
  exact mul_le_mul (i.constant.slope _) ((i.at_center hc).value i.constant w c y)
    (abs_nonneg _) (zero_le_one.trans i.constant.price.1)

theorem drive_change (hc : ‖c‖ ≤ E) (hd : ‖d‖ ≤ E) (y : Point 2) :
    |optical F w t s c y - optical F w t s d y| ≤
      (B * Optics.variation B E + B*(2*E)*Optics.variation B E)*‖c-d‖ := by
  have hb := zero_le_one.trans i.constant.price.1
  have hv := (Optics.price_pos i.constant.price.1 i.range.one).le
  have hh := (i.at_center hc).price_change (i.at_center hd) i.constant i.radius y
  rw [sub_self,abs_zero,zero_add] at hh
  have hg : chartDecay y ≤ 1 :=
    (Source.Lattice.chartDecay_le _).trans (Source.Decay.unit _)
  have h₁ := hh.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv hg) (norm_nonneg _))
  have h₂ := (i.at_center hc).length_change t d y
  rw [sub_self,abs_zero,zero_add] at h₂
  have h₃ := i.constant.change (F.t+Single.length t s c y) (F.t+Single.length t s d y)
  rw [add_sub_add_left_eq_sub] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₂ hb)
  simp only [optical,drive,neg_mul,neg_sub_neg,abs_sub_comm
    (codim F.ν (F.t+Single.length t s d y) * Single.field F w t s d y)]
  exact (difference (i.constant.slope _) h₁ h₄
    ((i.at_center hd).value i.constant w d y)).trans_eq (by ring)

end Inputs

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
