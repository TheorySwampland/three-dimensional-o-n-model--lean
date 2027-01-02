module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true source scales with the codimension of the magnetic field.
After normalization the high remainder and the low recovery error
share a fixed contraction margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control

open Filter
open Atlas (Cell)
open scoped Classical Topology

variable {n b : ℕ} {L D P ξ α δ Δ d ε : ℝ}

def scale (n : ℕ) (δ : ℝ) := (1/(n:ℝ))^(3-δ)

theorem scale_pos (hn : 0 < n) (δ : ℝ) : 0 < scale n δ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem scale_le (hn : 0 < n) (hδ : δ ≤ 1) : scale n δ ≤ 1 :=
  Real.rpow_le_one (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (by rw [one_mul]; exact_mod_cast hn)) (by linarith)

theorem scale_product (hn : 0 < n) (hb : 0 < b) (δ : ℝ) :
    scale (n*b) δ = scale n δ * (b:ℝ)^(-(3-δ)) := by
  rw [scale,scale,Nat.cast_mul,← div_div,Real.div_rpow
    (div_pos zero_lt_one (Nat.cast_pos.mpr hn)).le (Nat.cast_pos.mpr hb).le,
    div_eq_mul_inv,Real.rpow_neg (by positivity : 0 ≤ (b:ℝ))]

theorem scale_ratio (hn : 0 < n) (hb : 0 < b) (δ α : ℝ) :
    (b:ℝ)^3 * (b:ℝ)^(-α) * scale (n*b) δ = (b:ℝ)^(δ-α) * scale n δ := by
  have h : 0 < (b:ℝ) := by positivity
  rw [scale_product hn hb,← Real.rpow_natCast (b:ℝ) 3,mul_comm (scale n δ),
    ← mul_assoc,← Real.rpow_add h,← Real.rpow_add h]
  push_cast
  ring_nf

theorem scale_mesh (s : Atlas.Resolution) (k : ℕ) (hδ : δ ≤ 1) :
    scale (s.width k) δ ≤ ((s.b:ℝ)^(-(3-δ)))^k := by
  have hb := zero_lt_one.trans s.hb
  rw [Atlas.Resolution.width,scale_product s.hN (pow_pos hb _),Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (k:ℝ),
    Real.rpow_mul_natCast (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (scale_le s.hN hδ)

structure Small (L D P ξ : ℝ) : Prop where
  one : 1 ≤ L
  nonneg : 0 ≤ D
  positive : 0 ≤ P
  loss : 0 ≤ ξ
  margin : 8*L*ξ ≤ 1
  source : 4*L*D ≤ P

structure Rate (b : ℕ) (L Δ d δ : ℝ) : Prop where
  large : 1 < b
  upper : δ ≤ 1
  suppress : 4*L*(b:ℝ)^(1-d) ≤ 1
  nearby : (b:ℝ)^(δ-Δ) ≤ 2

theorem eventually_small (hL : 1 ≤ L) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ ∧ 8*L*ξ ≤ 1 := by
  have hp : 0 < 8*L := mul_pos (by norm_num) (zero_lt_one.trans_le hL)
  filter_upwards [self_mem_nhdsWithin,eventually_le_nhds (inv_pos.mpr hp) |>.filter_mono
    nhdsWithin_le_nhds] with ξ hξ h
  exact ⟨hξ,(mul_le_mul_of_nonneg_left h hp.le).trans_eq (mul_inv_cancel₀ hp.ne')⟩

theorem eventually_large (hd : 3 < d) (L : ℝ) :
    ∀ᶠ b : ℕ in atTop, 4*L*(b:ℝ)^(1-d) ≤ 1 := by
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < d-1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4*L)
  rw [mul_zero] at ht
  simpa only [neg_sub,Function.comp_apply] using ht.eventually_le_const zero_lt_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control
end
