module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition
import Mathlib.Tactic.Positivity

/-! Freeze the second harmonic at the end of a thermal row to obtain
a comparison on all radii for spatial averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Scale

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Qualification (amplitude)
open Equator.Window.Ramp.Budget.Trial.Spatial (Scale)

def charge (β : Length.Band) (R n : ℕ) : ℝ :=
  amplitude (XY.freeState β) (min n R)

def decay (δ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-δ)

variable {β : Length.Band} {α C δ K : ℝ} {R l n : ℕ}

theorem charge_scale (h : Power.Row (XY.freeState β) α C R) (_hr : 1 ≤ R) :
    Scale (charge β R) (3/2 : ℝ) C := by
  refine ⟨by norm_num, by norm_num, h.constant, fun n _ => h.free.amplitude_pos (min n R), ?_⟩
  intro l n hl hn
  have h₀ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₁ : 1 ≤ (n:ℝ)/l := (one_le_div h₀).mpr (Nat.cast_le.mpr hn)
  unfold charge
  by_cases hs : R ≤ l
  · rw [min_eq_right hs, min_eq_right (hs.trans hn), div_self (h.free.amplitude_pos _).ne']
    exact one_le_mul_of_one_le_of_one_le h.constant (Real.one_le_rpow h₁ (by norm_num))
  have hle : l ≤ R := by omega
  rw [min_eq_left hle]
  have he : l ≤ min n R := le_min hn hle
  refine (h.harmonic l _ hl he (min_le_right n R)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.constant)
  have h₂ : 1 ≤ ((min n R : ℕ) : ℝ)/l := (one_le_div h₀).mpr (Nat.cast_le.mpr he)
  refine (Real.rpow_le_rpow_of_exponent_le h₂ (sub_le_self _ h.pos.le)).trans ?_
  exact Real.rpow_le_rpow (zero_le_one.trans h₂)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left n R)) h₀.le) (by norm_num)

theorem decay_ratio (hl : 1 ≤ l) (hn : 1 ≤ n) :
    decay δ n / decay δ l = ((n:ℝ)/l)^(-δ) :=
  (Real.div_rpow (Nat.cast_pos.mpr hn).le (Nat.cast_pos.mpr hl).le (-δ)).symm

theorem decay_scale (hd : 0 < δ) (hd' : δ < 3) :
    Scale (decay δ) δ 1 := by
  refine ⟨hd,hd',le_rfl,fun n hn => Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _,?_⟩
  intro l n _ _
  simp only [decay, Real.rpow_neg (Nat.cast_nonneg _), Real.div_rpow (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), inv_div_inv, one_mul, le_refl]

theorem weaken {s : ℕ → ℝ} (h : Scale s δ C) (hk : C ≤ K) : Scale s δ K :=
  ⟨h.pos,h.small,h.constant.trans hk,h.positive,fun l n hl hn =>
    (h.ratio l n hl hn).trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Scale
end
