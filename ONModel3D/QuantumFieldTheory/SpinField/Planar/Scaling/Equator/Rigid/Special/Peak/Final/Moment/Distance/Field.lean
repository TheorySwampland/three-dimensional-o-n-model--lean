module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control both calibration factors with the fixed loss allowed in each distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {η U j N T C₀ K₀ : ℝ}

theorem inner_power (hR : 1 ≤ R) (hD : D = 10^4*R)
    (hb : β ∈ Ioc (0:ℝ) (1/2)) (hη : 7*β ≤ 7*η) :
    (D^β)^2 * R^(-3-8*η+4*η) ≤ 10^20 * D^(-3-β) := by
  have hp := zero_lt_one.trans_le hR
  rw [hD,mul_rpow (by norm_num) hp.le,mul_pow,← rpow_natCast (R^β),← rpow_mul hp.le,
    mul_assoc,← rpow_add hp,mul_rpow (by norm_num) hp.le,← mul_assoc]
  have hs : ((10^4:ℝ)^β)^2 ≤ (10:ℝ)^20*(10^4:ℝ)^(-3-β) := by
    rw [show -3-β = -(3+β) by ring,rpow_neg (by norm_num),← div_eq_mul_inv,
      le_div_iff₀ (by positivity),← rpow_natCast ((10^4:ℝ)^β),← rpow_mul (by norm_num),
      ← rpow_add (by norm_num)]
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10^4)
      (by push_cast; linarith only [hb.2] : β*↑(2:ℕ)+(3+β) ≤ (5:ℕ))).trans (by norm_num)
  exact mul_le_mul hs (rpow_le_rpow_of_exponent_le hR (by push_cast; linarith only [hη,hb.1]))
    (by positivity) (by positivity)

structure Field (F : Frame) (W : Window) (ω : Point 2 → ℝ) (c : Point 2)
    (a H β : ℝ) : Prop where
  start : 1 ≤ H
  size : 0 < a
  small : β ∈ Ioc (0:ℝ) (1/2)
  control : ∀ z, ‖F.position z‖ ≤ 4*W.L →
    |F.correction 1 z ω| ≤ H * depth (F.position z-c)^(β/2) * a

variable (y : Field F W ω c a H β)
include y

theorem Field.stage (hz : ‖F.position z‖ ≤ 4*W.L) :
    1 ≤ scale (depth c) (depth (F.position z-c)) H (2*β) ∧
      |F.correction 1 0 ω| ≤ scale (depth c) (depth (F.position z-c)) H (2*β)*a ∧
      |F.correction 1 z ω| ≤ scale (depth c) (depth (F.position z-c)) H (2*β)*a := by
  have hv := y.small.1
  have h₁ := one_le_rpow (depth_one c) (by positivity : 0 ≤ β/2)
  have h₂ := one_le_rpow (depth_one (F.position z-c)) (by positivity : 0 ≤ β/2)
  have hp := one_le_mul_of_one_le_of_one_le y.start h₁
  have h₀ := y.control 0 (by rw [Frame.position_zero,norm_zero]; exact (norm_nonneg _).trans hz)
  rw [Frame.position_zero,zero_sub,depth,norm_neg] at h₀
  rw [scale,show 2*β/4=β/2 by ring]
  exact ⟨one_le_mul_of_one_le_of_one_le hp h₂,
    h₀.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (zero_le_one.trans hp) h₂) y.size.le),
    (y.control _ hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans y.start) h₁) (zero_le_one.trans h₂)) y.size.le)⟩

theorem Field.near (hD : depth c = 10^4*R) (hc : depth c ≤ W.L) (hr : 1 ≤ R) :
    1 ≤ 2*H*depth c^β ∧
      ∀ z, ‖F.position z‖ ≤ 2*R → |F.correction 1 z ω| ≤ (2*H*depth c^β)*a := by
  have hp := y.start
  have hg := y.small.1
  have he := one_le_rpow (depth_one c) hg.le
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith only [hp]) he,fun z hz => ?_⟩
  have hw : ‖F.position z‖ ≤ 4*W.L := by linarith only [hD,hc,hz,hr]
  have hm : depth (F.position z-c) ≤ 2*depth c :=
    (first _ _).trans (by linarith only [hD,hz,hr])
  have h₂ := rpow_le_rpow (depth_pos _).le hm (half_pos hg).le
  have hu : (2:ℝ)^(β/2) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two
    (by linarith only [y.small.2] : β/2 ≤ 1)).trans_eq (rpow_one _)
  rw [mul_rpow zero_le_two (depth_pos _).le] at h₂
  have hv := h₂.trans (mul_le_mul hu (rpow_le_rpow_of_exponent_le (depth_one c)
    (half_le_self hg.le)) (rpow_nonneg (depth_pos _).le _) zero_le_two)
  exact (y.control _ hw).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hv (zero_le_one.trans hp)).trans_eq (by ring)) y.size.le)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
