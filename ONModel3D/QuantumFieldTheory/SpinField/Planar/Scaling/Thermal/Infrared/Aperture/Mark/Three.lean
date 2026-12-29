module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a repeated insertion only the two separate distances to the
ordinary endpoints matter. The two endpoints themselves may coincide.
All history tests stop at the prescribed row radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

local notation "ν" => XY.freeState b

open NearLeg (width)
open Critical (slidingConstant slidingConstant_pos)

private theorem density (hd : Density 1 c) (hc : 0 < c)
    (hw : (2:ℝ)^j * m b ≤ 1) (hk : k ≤ j) :
    Collision.Fusion.A ν (2^(j-k)) ≤ (((2:ℝ)^k)^3/c) * g b j := by
  have hb := in_band b.property
  have h := mono hb (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le j k))
  have hp := hd b b.property (2^j) (one_le_pow₀ one_le_two) (by simpa using hw)
  have hu : (2:ℝ)^j = 2^k * 2^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  unfold Collision.Fusion.A
  change boxSum ν (2^(j-k)) ≤ boxSum ν (2^j) at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [Threshold.boxDensity]
  push_cast
  rw [hu]
  field_simp
  exact le_rfl

private theorem charge (hg : Reheat.Growth η A C) (hA : 0 < A)
    (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ (b : Band) (j : ℕ), (2:ℝ)^j * m b ≤ 1 → ∀ k ≤ j,
      width (XY.freeState b) (23/8) (j-k) ≤
        (((2:ℝ)^k)^(23/8:ℝ) * F) * leg b j := by
  obtain ⟨F,hF,hf⟩ := Length.Marked.Transfer.uniform
    (by positivity : 0 < 1/2+η) (by linarith only [hη'] : 1/2+η < 1)
    (by linarith only [hη] : 3-(1/2+η) < 23/8) (by norm_num) (inv_pos.mpr hA)
  refine ⟨F,hF,fun b j h k hk => ?_⟩
  have hu := hg.history (L := 2^j) hA b.property (by simpa using h)
  rw [show 3/2+η = 1+(1/2+η) by ring] at hu
  have he : (2:ℝ)^j / 2^(j-k) = 2^k := by
    rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hk]
  have ht := Long.Range.dyadicWeight_scale (Collision.Fusion.B (XY.freeState b))
    (23/8) (Nat.sub_le j k)
  rw [he] at ht
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (Ratio.Mark.width_same (hf b j hu)) (by positivity))

theorem three (hd : Density 1 c) (hc : 0 < c) (hg : Reheat.Growth η A C)
    (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ 1/4) (k : ℕ) :
    ∃ U > (0:ℝ), ∀ (b : Band) (j : ℕ), (2:ℝ)^j * m b ≤ 1 → k ≤ j →
      ∀ x y z : Site, (2:ℝ)^(j-k) ≤ ‖y-x‖ → (2:ℝ)^(j-k) ≤ ‖z-x‖ →
        fourPoint (XY.freeState b) y z x x ≤ U * leg b j * g b j := by
  obtain ⟨F,hF,hf⟩ := charge hg hA hη hη'
  obtain ⟨Z,hZ,hz⟩ := Ratio.control (by norm_num : 0 ≤ (23:ℝ)/8) (by norm_num)
  have h₁ := zero_lt_one.trans_le hF
  have h₂ := zero_lt_one.trans_le hZ
  have h₃ := slidingConstant_pos
  refine ⟨Z*slidingConstant * (((2:ℝ)^k)^3/c) * (((2:ℝ)^k)^(23/8:ℝ)*F),
    by positivity,fun b j hm hj x y z hy hz' => ?_⟩
  have hν := Length.Return.Active.band b
  rw [fourPoint_swap]
  refine (Ratio.Mark.one_leg hν hZ (hz b b.property) (le_refl (j-k))
    (x := x) (u := y) (v := z) (by rw [dist_comm,dist_eq_norm]; simpa using hy)
    (by rw [dist_comm,dist_eq_norm]; simpa using hz')).trans ?_
  have hp : 0 < g b j := hν.axial_pos _
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (density hd hc hm hj) (by positivity))
    (hf b j hm k hj) (hν.width_pos _ _).le (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
