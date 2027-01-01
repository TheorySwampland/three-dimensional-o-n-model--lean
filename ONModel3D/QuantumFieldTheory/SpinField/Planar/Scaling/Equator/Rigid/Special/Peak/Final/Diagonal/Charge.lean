module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform half-Hölder comparison in the source centre,
and a decay estimate for a source fixed at the origin. -/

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

def cost (B E : ℝ) :=
  B * Optics.variation B E + (B * Optics.variation B E + B*(2*E)*Optics.variation B E)

structure Price (F : Frame) (w : Window) (t s E K : ℝ) : Prop where
  positive : 0 ≤ K
  shift : ∀ c, ‖c‖ ≤ E → ∀ d, ‖d‖ ≤ E → ‖c-d‖ ≤ 1 →
    ∀ y ≠ 0, ‖y‖ ≤ 2*E →
    |leg F w t s c y - leg F w t s d y| ≤
      K*Single.shape w.u y*‖c-d‖^(1/2:ℝ)
  decay : ∀ y, 1 ≤ ‖y‖ → |leg F w t s 0 y| ≤ K*chartDecay y

theorem Price.mono (h : Price F w t s E K) (hw : 0 ≤ w.u) (hk : K ≤ H) : Price F w t s E H := by
  refine ⟨h.positive.trans hk,fun c hc d hd hl y hy he => ?_,fun y hy => ?_⟩
  · exact (h.shift c hc d hd hl y hy he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (by unfold Single.shape; positivity)) (by positivity))
  exact (h.decay y hy).trans (mul_le_mul_of_nonneg_right hk (chartDecay_pos _).le)

theorem Inputs.price (i : Inputs F w t s E B G) (hg : 0 ≤ G) :
    Price F w t s E (cost B E * G) := by
  have hp := zero_lt_one.trans_le i.constant.price.1
  have he := zero_lt_one.trans_le i.range.one
  have hv := Optics.price_pos i.constant.price.1 i.range.one
  refine ⟨by unfold cost; positivity,fun c hc d hd h y hy hu => ?_,fun y hy => ?_⟩
  · have h₀ := i.drive_change hc hd y
    have h₁ := i.charge.sensor_change c hc d hd y hy hu
    have h₂ := i.charge.sensor d hd y hy hu
    have hm : ‖c-d‖ ≤ ‖c-d‖^(1/2:ℝ) := by
      rw [← sqrt_eq_rpow]
      exact Optics.root_gain h
    rw [factor,factor]
    exact (difference (i.drive_value hc y) h₁
      (h₀.trans (mul_le_mul_of_nonneg_left hm (by positivity))) h₂).trans_eq
      (by unfold cost; ring)
  have hm : Optics.amplitude B E ≤ Optics.variation B E :=
    Optics.variation_ge i.constant.price.1 i.range.one
  have ha : B*Optics.amplitude B E ≤ cost B E :=
    (mul_le_mul_of_nonneg_left hm hp.le).trans (le_add_of_nonneg_right (by positivity))
  rw [factor,abs_mul]
  refine (mul_le_mul (i.drive_decay (c := 0) (by simpa using he.le) y) (i.charge.far y hy)
    (abs_nonneg _) ((abs_nonneg _).trans (i.drive_decay (c := 0) (by simpa using he.le) y))).trans ?_
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hg) (chartDecay_pos _).le

theorem moderate (hb : 1 ≤ B) : Optics.Moderate (cost B) := by
  have hp := zero_le_one.trans hb
  unfold cost Optics.variation Optics.amplitude Optics.cost
  repeat' first
    | exact Optics.Moderate.variable_price
    | apply Optics.Moderate.add
    | apply Optics.Moderate.mul
    | apply Optics.Moderate.pow
    | apply Optics.Moderate.constant; positivity

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
