module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At exponential displacement the auxiliary panel is still
only singly exponential. The local cutoff, by contrast, pays
a quadratic exponent for every recentering error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open scoped Topology Classical

variable {m d n M N B H L t a : ℕ} {c C δ ε : ℝ}

def extent (m d B L : ℕ) := Translate.size m d (spread B L) (room (wider B) L)

theorem size_le (hn : n ≤ room (wider B) L) :
    Translate.size m d (spread B L) n ≤ extent m d B L :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)

theorem extent_bound (m d B : ℕ) :
    ∃ b ≥ (1:ℝ), ∀ᶠ L : ℕ in atTop,
      1+((2*extent m d B L:ℕ):ℝ) ≤ gain b L := by
  let b := max 1 (B*log 2:ℝ)
  have hb : 1 ≤ b := le_max_left ..
  let A : ℝ := 1+2*span d*(4+width m+m+1)
  refine ⟨b+1,by linarith,?_⟩
  filter_upwards [polynomial (wider B) 1 (zero_lt_one.trans_le hb),
    gain_later A (show b < b+1 by linarith)] with L h ha
  rw [one_mul] at h
  have hp : (spread B L:ℝ) ≤ gain b L := (spread_cast B L).trans_le (gain_mono (le_max_right ..) _)
  have hg := gain_one (zero_le_one.trans hb) L
  refine le_trans ?_ ha
  unfold extent Translate.size combine A
  push_cast
  have hs : (4:ℝ)*spread B L + (spread B L*width m + m) + (room (wider B) L:ℝ) ≤
      (4+width m+m+1)*gain b L := by
    linarith only [hp,h,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (width m)),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg m)]
  linarith only [hg,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (span d))]

theorem tail_price (m d a B t : ℕ) (C : ℝ) (hC : 0 < C) (hc : 0 < c) (ε : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ M ∈ Set.Icc (L^2) (room (wider B) L),
      ∀ z ≥ gain (-(B:ℝ)) L,
        gain 1 L ^ d * (gain 1 L * (1+((2*Translate.size m d (spread B L) M:ℕ):ℝ))^a *
          (C*exp (-(c*M)))) ≤ gain ε L * z^t := by
  obtain ⟨b,hb,he⟩ := extent_bound m d B
  let D : ℝ := d*1+(1+a*b)+1
  filter_upwards [he,gain_constant C one_pos,
    quadratic hc D (ε+t*(-(B:ℝ)))] with L he hL ht M hM z hz
  have hN : 1+((2*Translate.size m d (spread B L) M:ℕ):ℝ) ≤ gain b L :=
    le_trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (size_le hM.2)))) he
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN a) (gain_pos ..).le)
      (mul_le_mul_of_nonneg_right hL (exp_pos _).le) (by positivity)
      (mul_nonneg (gain_pos ..).le (pow_nonneg (gain_pos ..).le _)))
        (pow_nonneg (gain_pos ..).le d)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gain_pos ..).le hz t) (gain_pos ..).le)
  conv_rhs => rw [gain_pow,← gain_add]
  rw [gain_pow,gain_pow]
  refine (le_of_eq ?_).trans (ht M hM.1)
  unfold D
  simp only [gain_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
