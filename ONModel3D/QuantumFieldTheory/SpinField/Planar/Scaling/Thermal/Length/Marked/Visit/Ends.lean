module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale

/-! On each annulus about the designated endpoint, the remote spin
keeps its original magnetic price. The charge budget uses the radius
of the annulus, including for the auxiliary mirror displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian NearLeg Bridge StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)
open NearLeg.Mirror (tip)
open Charge.Tail (radius)

variable {ν : State} {ρ Z : ℝ} {R i j : ℕ} {a b x : Site} {S : Finset Site}

def price (Z : ℝ) : ℝ := factor + Z * (factor + slidingConstant)

theorem price_pos (hz : 1 ≤ Z) : 0 < price Z := by
  have h₁ := factor_pos
  have h₂ := slidingConstant_pos
  have h₃ := zero_lt_one.trans_le hz
  unfold price
  positivity

theorem density (hν : Active ν) (hR : 0 < R) (hx : (R : ℝ) ≤ 8 * ‖x‖) :
    A ν (radius x) ≤ (factor + slidingConstant) * A ν R := by
  have ha := hν.A_pos hR
  rcases le_total ‖x‖ (3 * (R : ℝ)) with h | h
  · exact (Ratio.Window.density_near hν hR hx h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right slidingConstant_pos.le) ha.le)
  exact (Return.Triple.outer_density hν hR (by linarith only [h, Nat.cast_nonneg (α := ℝ) R] :
      (R : ℝ) ≤ ‖x‖)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left factor_pos.le) ha.le)

theorem ends (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ j, Control ν ρ j Z)
    (hR : 0 < R) (hi : 8 * (2 : ℝ) ^ i ≤ R) (hab : (R : ℝ) ≤ 4 * dist a b)
    (hs : ∀ y ∈ S, (2 : ℝ) ^ i ≤ 8 * dist a y ∧ (R : ℝ) ≤ 4 * dist b y) :
    Ratio.Window.Ends ν ρ i a b S (price Z * A ν R) := by
  have hz := zero_lt_one.trans_le hZ
  have ha := hν.A_pos hR
  have hf := factor_pos
  have hc := slidingConstant_pos
  have hp : 0 < (2 : ℝ) ^ i := by positivity
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hj {j : ℕ} (hj : 64 * 2 ^ j ≤ 2 ^ i) : 64 * (2 : ℝ) ^ j ≤ 2 ^ i := by
    exact_mod_cast hj
  have aux {y : Site} (hy : (R : ℝ) ≤ 8 * dist b y) : twoPoint ν (b-y) ≤ price Z * A ν R :=
    (Ratio.Window.point_near hν hR (by rw [← dist_eq_norm]; exact hy)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le)
  have hu := aux (y := a) (by rw [dist_comm]; linarith only [hR', hab])
  refine ⟨mul_nonneg (price_pos hZ).le ha.le, dist_pos.mp (by linarith only [hab, hR']),
    fun y hy => (hs y hy).1, fun y hy => by linarith only [hi, hp, (hs y hy).2],
    hu, fun y hy => aux (by linarith only [hR', (hs y hy).2]), ?_, ?_⟩
  · rintro j hj' z (rfl | ⟨y, hy, hz'⟩)
    · exact hu
    apply aux
    have h₁ := dist_triangle b z y
    have h₂ := hz'.dist_le
    rw [Nat.cast_pow, Nat.cast_two] at h₂
    linarith only [hi, hp, (hs y hy).2, hj hj', h₁, h₂]
  · intro j hj' y hy t
    have hd : (R : ℝ) ≤ 8 * ‖b-y‖ := by
      rw [← dist_eq_norm]
      linarith only [hR', (hs y hy).2]
    have hw := hν.width_pos ρ j
    rw [fourPoint_comm_right, Return.Label.center hν]
    have hv : (2 : ℝ)^j ≤ ‖tip (2^j) t y-y‖ := by
      rw [← dist_eq_norm, Mirror.tip_dist, Nat.cast_pow, Nat.cast_two]
    refine (h j _ _ hv (by linarith only [hi, hp, hd, hj hj'])).trans ?_
    rw [mul_comm (width _ _ _)]
    apply mul_le_mul_of_nonneg_right _ hw.le
    refine (mul_le_mul_of_nonneg_left (density hν hR hd) hz.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hf.le) ha.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
end
