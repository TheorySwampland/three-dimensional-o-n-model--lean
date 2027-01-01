module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the near regime the interpolation loss fits inside half the strict distance gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {γ Z T N Q P : ℝ}

namespace Scale

variable (h : Scale K C p β ρ L c x)
include h

theorem high_exp :
    high K C ρ L c x ^ portion C β ≤
      K*ρ^(-(1/100:ℝ)) * (depth x * (L*depth c))^(C*portion C β) := by
  have hk := h.amp
  have hh := h.ratio
  have hp := hh.1
  have hx := depth_pos x
  have hd := h.product
  obtain ⟨-,h₁,h₂,-⟩ := h.fraction
  have h₀ := (rpow_le_rpow_of_exponent_le hk h₁).trans_eq (rpow_one K)
  have hm : ρ^(-(C*portion C β)) ≤ ρ^(-(1/100:ℝ)) :=
    rpow_le_rpow_of_exponent_ge hp hh.2 (neg_le_neg h₂)
  have he : radius ρ L c x = ρ⁻¹ * (depth x * (L*depth c)) := by
    unfold radius; ring
  rw [high,he,mul_rpow (by positivity) (by positivity),← rpow_mul (by positivity),
    mul_rpow (by positivity) (by positivity),inv_rpow hp.le,← rpow_neg hp.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₀ hm (by positivity) (by positivity)) (by positivity)

theorem mild (hx : depth x ≤ gate K C L c) :
    high K C ρ L c x ^ portion C β ≤
      4*K^2*ρ^(-(1/100:ℝ)) * (L*depth c)^(β/2) := by
  have hk := h.amp
  have hh := h.ratio.1
  have hp := depth_pos x
  have hd := h.product
  have hc := h.cost
  obtain ⟨h₀,-,h₁,h₂⟩ := h.fraction
  have hv : depth x*(L*depth c) ≤ 4*K*(L*depth c)^(reach C+1) := by
    rw [rpow_add (zero_lt_one.trans_le hd),rpow_one,← mul_assoc (4*K)]
    exact mul_le_mul_of_nonneg_right hx (zero_le_one.trans hd)

  have hb := rpow_le_rpow (by positivity) hv (by positivity : 0 ≤ C*portion C β)
  rw [mul_rpow (show 0 ≤ 4*K by positivity) (by positivity),← rpow_mul (zero_le_one.trans hd),
    ← mul_assoc (reach C+1)] at hb
  have hm := hb.trans (mul_le_mul
    ((rpow_le_rpow_of_exponent_le (by linarith only [hk] : 1 ≤ 4*K)
      (by linarith only [h₁] : C*portion C β ≤ 1)).trans_eq (rpow_one _))
    (rpow_le_rpow_of_exponent_le hd h₂) (by positivity) (by positivity))
  exact h.high_exp.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ K*ρ^(-(1/100:ℝ)))).trans_eq (by ring))

theorem far :
    high K C ρ L c x ^ portion C β ≤
      K*ρ^(-(1/100:ℝ)) * (depth x^(1/4:ℝ) * (L*depth c)) := by
  have hk := h.amp
  have hh := h.ratio.1
  have hp := depth_one x
  have hd := h.product
  have h₁ := h.fraction.2.2.1
  refine h.high_exp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_rpow (zero_le_one.trans hp) (zero_le_one.trans hd)]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hp (by linarith only [h₁]))
    ((rpow_le_rpow_of_exponent_le hd (by linarith only [h₁] : C*portion C β ≤ 1)).trans_eq
      (rpow_one _)) (by positivity) (by positivity)

end Scale
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
