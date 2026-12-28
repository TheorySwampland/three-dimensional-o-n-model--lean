module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Rate

/-! Use the same two physical separations on the two finite tables.
Moving out to the doubled inner wall and moving in past the last layer
cost only a fixed number of doublings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open Critical.Drop (axial)
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Magnify (radius_mul Small)

variable {X : Row} {x M : ℝ} {d k : ℕ}

private theorem placement (X : Row) (hx : 1 ≤ x) (hk : 17 ≤ k) :
    let t := X.radius x
    let s := X.radius (64*x)
    let L := X.radius (2^k*x)
    let l := X.radius (512*x)
    let b := X.radius (2^k*x / 4)
    8*t ≤ s ∧ 4*(s+1) ≤ l ∧ ∃ R : ℕ, l ≤ R ∧ 128*R ≤ L-1 ∧ b ≤ 64*R := by
  intro t s L l b
  have hx' := zero_le_one.trans hx
  have ht : 1 ≤ t := X.radius_pos hx
  have hs : 64*t ≤ s := by simpa [s,t] using radius_mul X 64 hx'
  have hl : 8*s ≤ l := by
    have h := radius_mul X 8 (show 0 ≤ 64*x by positivity)
    norm_num [← mul_assoc] at h
    exact h
  have hb : 64*l ≤ b := by
    refine (radius_mul X 64 (show 0 ≤ 512*x by positivity)).trans (X.radius_mono ?_)
    have hp : (131072:ℝ) ≤ 2^k := by
      exact (by norm_num : (131072:ℝ) ≤ 2^17).trans <| pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hk
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hp hx']
  have hL : 4*b ≤ L := by
    refine (radius_mul X 4 (show 0 ≤ 2^k*x / 4 by positivity)).trans (X.radius_mono ?_)
    push_cast
    linarith
  exact ⟨by omega, by omega, b/64+1, by omega, by omega, by omega⟩

theorem AxialBound.small (h : AxialBound M d)
    (hb : X.β ∈ Set.Icc (betaChi / 2) betaChi) (hx : 1 ≤ x) (hk : 17 ≤ k)
    (hd : d ≤ X.radius x) (hm : (X.radius (2^k*x) : ℝ) * m X.β ≤ 1) :
    Small X x k (M * (axial X.state (X.radius (2^k*x / 4)) /
      axial X.state (X.radius (512*x)))^2) := by
  obtain ⟨ha,hl,R,hR,hL,hu⟩ := placement X hx hk
  have hm' : ((X.radius (2^k*x) - 1 : ℕ) : ℝ) * m X.β ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
      (m_nonneg (Length.in_band hb))).trans hm
  constructor
  · exact h _ hb _ _ _ _ R _ (by omega) (by omega) hl hR (by omega) hu hm
  · exact h _ hb _ _ _ _ R _ (by omega) (by omega) (by omega) hR hL hu hm'

theorem small_mono {a b : ℝ} (h : Small X x k a) (hab : a ≤ b) :
    Small X x k b := ⟨h.1.trans hab,h.2.trans hab⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
