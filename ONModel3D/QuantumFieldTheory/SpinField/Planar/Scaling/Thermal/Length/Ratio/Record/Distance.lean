module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit

/-! A record endpoint cannot be far from the outer scale. The
one-box gain has power three and the ordinary density supplies one
power of the ratio of radii. The remaining power two is strictly
smaller than the exponent in the charge envelope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

open StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)
open NonGaussian NonGaussian.NearLeg
open Collision.Fusion (A B)
open Return (Active)

variable {β c D U ρ : ℝ} {i j : ℕ}

theorem magnetic_drop (hc : 0 < c) (hd : Density D c)
    (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hij : i ≤ j)
    (hw : (2:ℝ)^j * m β ≤ D) :
    c * ((2:ℝ)^(j-i) * g β j) ≤ pointDecayConstant * slidingConstant * g β i := by
  have hβ := in_band hb
  have hν := Active.of_mem hβ
  have hP := pointDecayConstant_pos
  have hS := slidingConstant_pos
  have hu : g β j ≤ pointDecayConstant * A (XY.freeState β) (2^j) :=
    Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two)
  have hl : c * A (XY.freeState β) (2^i) ≤ g β i :=
    hd β hb (2^i) (one_le_pow₀ one_le_two) (by
      simpa only [Nat.cast_pow,Nat.cast_two] using dyadic_mono hβ hij hw)
  have hs := Mark.density_slide hν (by positivity : 0 < (2:ℕ)^i)
    (by positivity : 0 < (2:ℕ)^(j-i))
  rw [← pow_add,Nat.sub_add_cancel hij,Nat.cast_pow,Nat.cast_two] at hs
  calc
    _ ≤ c * (pointDecayConstant * ((2:ℝ)^(j-i) * A (XY.freeState β) (2^j))) := by
      rw [mul_left_comm pointDecayConstant]
      gcongr
    _ ≤ c * (pointDecayConstant * (slidingConstant * A (XY.freeState β) (2^i))) := by gcongr
    _ = pointDecayConstant * slidingConstant * (c * A (XY.freeState β) (2^i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem cancel {s P V x y b : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hp : 0 < P) (hx : 0 < x) (hy : 0 < y) (hb : 0 < b)
    (h : c * (s*y) ≤ P*x)
    (h' : x^2 * (b/x) ≤ V * s^3 * (U * y * ((s⁻¹)^ρ * b))) :
    s^(ρ-2) ≤ P * (V * U) / c := by
  rw [Real.inv_rpow hs.le,sq,mul_assoc x,mul_div_cancel₀ _ hx.ne'] at h'
  have h₁ : x * s^ρ ≤ V * U * s^3 * y := by
    field_simp at h'
    linarith only [h']
  have h₂ := (mul_le_mul_of_nonneg_right h (show 0 ≤ s^ρ by positivity)).trans
    (by rw [mul_assoc P]; exact mul_le_mul_of_nonneg_left h₁ hp.le :
      P*x*s^ρ ≤ P*(V*U*s^3*y))
  rw [Real.rpow_sub hs,Real.rpow_two]
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hs hy)
  linarith only [h₂]

theorem radius_bound (hc : 0 < c) (hd : Density D c) (h : CommonHit D)
    (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hij : i + h.L ≤ j)
    (hw : (2:ℝ)^j * m β ≤ D)
    (he : width (XY.freeState β) ρ j = ((2:ℝ)^i / 2^j)^ρ * B (XY.freeState β) (2^i))
    (hs : ∀ z, ∀ e ∈ ends h.a h.A j z, splitPair β (h.B*2^i) z e * relative β i ≤
      U * g β j * width (XY.freeState β) ρ j) :
    ((2:ℝ)^(j-i))^(ρ-2) ≤ pointDecayConstant * slidingConstant * (h.K^4 * U) / c := by
  have ij : i ≤ j := by omega
  have hP := pointDecayConstant_pos
  have hS := slidingConstant_pos
  have hp (k : ℕ) : 0 < g β k := free_axial_pos (in_band hb).1 _
  apply cancel hc (by positivity) (by positivity) (hp i) (hp j)
    (amplitude_pos (in_band hb).1 (2^i)) (magnetic_drop hc hd hb ij hw)
  have ht := h.pair hb hij hw hs
  have he' : (2:ℝ)^j / 2^i = (2:ℝ)^(j-i) := by
    rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel ij]
  rw [he,he',← inv_div ((2:ℝ)^j),he'] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
