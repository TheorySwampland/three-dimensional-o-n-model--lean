module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Visit

/-! Either endpoint can supply the long side of a bridge. When both
sides are long, the two translated decay bounds can be evaluated at
half the prescribed distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian Scaling Scaling.Collision
open Threshold (axial axial_nonneg)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ p : ℝ}

private theorem decay_half (hp : 0 ≤ p) {r : ℝ} (hr : 0 < r) {a y : Site}
    (ha : r ≤ 2 * ‖a-y‖) : decay p (y-a) ≤ 2 ^ p * r ^ (-p) := by
  have ht : r / 2 ≤ 1 + ‖y-a‖ := by
    rw [norm_sub_rev y a]
    linarith only [ha]
  have he := Real.rpow_le_rpow_of_nonpos (half_pos hr) ht (neg_nonpos.mpr hp)
  rwa [Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
    mul_comm] at he

theorem both (h : Magnetic ν S z μ Δ) (hp : 3/2 < p) {C : ℝ} (hC : 0 < C)
    (hb : ∀ i : ℕ, NearLeg.width ν (11/4) i ≤ C * ((2:ℝ)^i)^(-p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ a b y : Site,
      ((2:ℝ)^j ≤ ‖a-b‖ → Bridge.fourPoint ν y y a b ≤ K * axial ν (2^j) * cloud p a b y) ∧
      ((2:ℝ)^j ≤ 2*‖a-y‖ → (2:ℝ)^j ≤ 2*‖b-y‖ →
        Bridge.fourPoint ν y y a b ≤ K * axial ν (2^j) * ((2:ℝ)^j)^(-p)) := by
  obtain ⟨D,hD,hv⟩ := point h hp hC hb
  let K := max D (D * (2 * 2 ^ p))
  refine ⟨K,hD.trans_le (le_max_left ..),?_⟩
  intro j a b y
  have hx := axial_nonneg h.free (2^j)
  have hr : 0 < (2:ℝ)^j := by positivity
  constructor
  · intro hdist
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D _) hx) (cloud_pos p a b y).le)
    by_cases hlong : (2:ℝ)^j ≤ 2*‖b-y‖
    · exact hv j a b y hlong
    have htri := dist_triangle_right a b y
    simp only [dist_eq_norm] at htri
    rw [Bridge.fourPoint_comm_right, show cloud p a b y = cloud p b a y from add_comm ..]
    exact hv j b a y (by linarith only [htri,hdist,hlong])
  · intro ha hb'
    have hp' : 0 ≤ p := by linarith only [hp]
    have hw : cloud p a b y ≤ 2 * 2 ^ p * ((2:ℝ)^j)^(-p) :=
      (add_le_add (decay_half hp' hr ha) (decay_half hp' hr hb')).trans_eq (by ring)
    refine (hv j a b y hb').trans ((mul_le_mul_of_nonneg_left hw (mul_nonneg hD.le hx)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D _) hx) (Real.rpow_pos_of_pos hr (-p)).le)
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
