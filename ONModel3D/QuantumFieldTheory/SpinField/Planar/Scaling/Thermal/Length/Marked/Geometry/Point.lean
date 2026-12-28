module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch

/-! The distant ordinary edge is paid at its own outer radius.
The short edge of the three-point function only uses the independent
charge history at the inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open Filter NonGaussian Bridge NearLeg
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)

variable {ν : State} {i j d : ℕ} {p C ρ K Z : ℝ} {x y v : Site}

theorem outer (hp : 1 ≤ p) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j : ℕ in atTop, ∀ {ν : State}, Active ν →
      Charge.Regular (boxSum ν) p C (2^j) → ∀ {r : ℕ}, 4*r ≤ 2^j →
        ∀ x ∈ remote (2^j), ∀ z ∈ box (5*r/2),
          twoPoint ν (x-z) ≤ K * A ν (2^j) ∧ A ν (2^j) ≤ K * twoPoint ν (x-z) := by
  obtain ⟨F,_,hf⟩ := lower hp hC 10
  let K := max 1 (max factor F)
  have h₁ : factor ≤ K := (le_max_left ..).trans (le_max_right ..)
  have h₂ : F ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,le_max_left ..,?_⟩
  filter_upwards [hf] with j hj ν hν hr r hs x hx z hz
  obtain ⟨hd,hm⟩ := remote_gap hs hx hz
  exact ⟨(Ratio.Mark.short_leg hν (by positivity) hd).trans
    (mul_le_mul_of_nonneg_right h₁ (hν.A_pos (by positivity)).le),
    (hj hν hr _ hm).trans (mul_le_mul_of_nonneg_right h₂ (hν.twoPoint_nonneg _))⟩

theorem short_error (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ k, Control ν ρ k Z)
    (hr : Charge.Regular (B ν) (-ρ) C (2^i)) (hd : d ≤ i) (hij : i ≤ j)
    (hy : (↑(2^j:ℕ):ℝ) ≤ dist x y) (hv : (↑(2^(i-d):ℕ):ℝ) ≤ dist v y)
    (hg : A ν (2^j) ≤ K * twoPoint ν (x-y)) :
    H ν y x v ≤ twoPoint ν (x-y) *
      ((Z * slidingConstant * K * (((2:ℝ)^d)^ρ * C)) * B ν (2^i)) := by
  have hz := zero_lt_one.trans_le hZ
  have hs := slidingConstant_pos
  have hw : width ν ρ (i-d) ≤ (((2:ℝ)^d)^ρ * C) * B ν (2^i) := by
    have he : (2:ℝ)^i / 2^(i-d) = 2^d := by
      rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hd]
    have h₁ := Long.Range.dyadicWeight_scale (B ν) ρ (Nat.sub_le i d)
    rw [he] at h₁
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (Ratio.Mark.width_same hr) (by positivity))
  rw [H,fourPoint_comm_right]
  refine (Ratio.Mark.one_leg hν hZ h ((Nat.sub_le i d).trans hij) (x := y) (u := v) (v := x)
    (by rw [dist_comm]; exact hv) (by rw [dist_comm]; exact hy)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hw
    (hν.width_pos _ _).le (mul_nonneg (by positivity) ((hν.A_pos (by positivity)).le.trans hg))).trans_eq
      (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
