module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Variance

/-! Multiplying the field and the anisotropy by `u ^ (23 - Q)` puts the two
differential inequalities in the variables of `Moderate.Pressure`. The scale
is fixed throughout each integration interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Moderate.Variance (gauge gauge_eq)

variable {u v h m S K D ε : ℝ}

/-- Conversion factor from the five-plane parameters to the powers used in the
finite-volume differential inequalities. -/
def scale (u : ℝ) : ℝ := u ^ (23 - Q)

theorem scale_pos (hu : 0 < u) : 0 < scale u := Real.rpow_pos_of_pos hu _

theorem scale_le (hu : 0 < u) (hu1 : u ≤ 1) : scale u ≤ 1 :=
  Real.rpow_le_one hu.le hu1 (by norm_num [Q])

theorem scale_cost (hu : 0 < u) : scale u * u ^ Q = u ^ 23 := by
  rw [scale, ← Real.rpow_add hu, sub_add_cancel]
  norm_num

theorem scale_field (hu : 0 < u) : scale u * u ^ (Q - 2) = u ^ 21 := by
  rw [scale, ← Real.rpow_add hu]
  norm_num [Q]

theorem scale_plane (hu : 0 < u) : scale u * u ^ (Q - 4) = u ^ 19 := by
  rw [scale, ← Real.rpow_add hu]
  norm_num [Q]

theorem split_power (hu : 0 < u) (i : ℕ) : u ^ (Q - i) * u ^ i = u ^ Q := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hu, sub_add_cancel]

/-- Below the terminal field the true scale is no larger than the rescaled
twenty-third root. -/
theorem field_scale (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hvm : v ^ 23 = scale u * (h * m)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ v ∧ w ^ Q = h * m ∧ gauge w m ≤ gauge v m := by
  have hd := scale_pos hu
  have hQ : 0 < Q := by norm_num [Q]
  have hm : 0 < h * m := pos_of_mul_pos_right (hvm ▸ pow_pos hv 23) hd.le
  let w := (h * m) ^ Q⁻¹
  have hw : 0 < w := Real.rpow_pos_of_pos hm _
  have hwQ : w ^ Q = h * m := Real.rpow_inv_rpow hm.le hQ.ne'
  have hwv : w ≤ v := by
    refine (Real.rpow_le_rpow_iff hw.le hv.le hQ).mp (le_of_mul_le_mul_left ?_ hd)
    rw [hwQ, ← hvm, ← scale_cost hv]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hv.le hvu (by norm_num [Q] : 0 ≤ 23 - Q)) (by positivity)
  refine ⟨w, hw, hwv, hwQ, ?_⟩
  rw [gauge_eq hw, gauge_eq hv]
  gcongr

/-- Above half the prescribed field cost, lowering both exponents preserves
the comparison up to the same factor two. -/
theorem power_compare (hu : 0 < u) (hv : 0 < v) (h : u ^ Q ≤ 2 * v ^ Q) (i : ℕ)
    (hi : (i:ℝ) ≤ Q) : u ^ (Q - i) ≤ 2 * v ^ (Q - i) := by
  rcases le_total u v with h1 | h1
  · exact (Real.rpow_le_rpow hu.le h1 (sub_nonneg.mpr hi)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine le_of_mul_le_mul_right ?_ (pow_pos hv i)
  calc
    _ ≤ u ^ (Q - i) * u ^ i := by gcongr
    _ = u ^ Q := split_power hu i
    _ ≤ 2 * v ^ Q := h
    _ = _ := by rw [mul_assoc, split_power hv]

/-- The scalar estimate needed in the anisotropy differential inequality. -/
theorem spread_scale (hK : 0 ≤ K) (hu : 0 < u) (hv : 0 < v) (hD : m ^ 4 ≤ D)
    (huv : u ^ Q ≤ 2 * v ^ Q) (hε : ε ≤ u ^ 8)
    (h : v ^ Q * S ≤ K * gauge v m + ε) :
    u ^ (Q - 4) * S ≤ (4 * K + 2) * (u ^ 4 + D) := by
  have hD0 : 0 ≤ D := (by positivity : 0 ≤ m ^ 4).trans hD
  have h1 : gauge v m ≤ 2 * v ^ 8 + v ^ 4 * D := by
    rw [gauge_eq hv]
    have h2 : m ^ 4 * v ^ 4 ≤ D * v ^ 4 := by gcongr
    linarith only [h2, show 0 ≤ v ^ 4 * (v ^ 2 - m ^ 2) ^ 2 by positivity,
      pow_pos hv 8, show 0 ≤ D * v ^ 4 by positivity]
  have h4 : u ^ (Q - 4) * v ^ 4 ≤ 2 * v ^ Q := by
    calc
      _ ≤ 2 * v ^ (Q - (4:ℕ)) * v ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using power_compare hu hv huv 4 (by norm_num [Q])
      _ = _ := by rw [mul_assoc, split_power hv]
  have h5 : u ^ (Q - 4) * v ^ 8 ≤ 2 * (u ^ 4 * v ^ Q) := by
    have h6 : u ^ (Q - 4) = u ^ 4 * u ^ (Q - (8:ℕ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu]
      norm_num [Q]
    calc
      _ = u ^ 4 * (u ^ (Q - (8:ℕ)) * v ^ 8) := by rw [h6, mul_assoc]
      _ ≤ u ^ 4 * (2 * v ^ (Q - (8:ℕ)) * v ^ 8) := by
        gcongr u ^ 4 * (?_ * v ^ 8)
        exact power_compare hu hv huv 8 (by norm_num [Q])
      _ = _ := by rw [mul_assoc 2, split_power hv]; ring
  have h6 : u ^ (Q - 4) * u ^ 8 ≤ 2 * (u ^ 4 * v ^ Q) := by
    have h7 : u ^ (Q - 4) * u ^ 4 = u ^ Q := by simpa using split_power hu 4
    calc
      _ = u ^ 4 * (u ^ (Q - 4) * u ^ 4) := by ring
      _ ≤ u ^ 4 * (2 * v ^ Q) := by rw [h7]; gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hv Q)
  calc
    _ = u ^ (Q - 4) * (v ^ Q * S) := by ring
    _ ≤ u ^ (Q - 4) * (K * (2 * v ^ 8 + v ^ 4 * D) + u ^ 8) :=
      mul_le_mul_of_nonneg_left (h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hK) hε))
        (by positivity)
    _ = K * (2 * (u ^ (Q - 4) * v ^ 8) + D * (u ^ (Q - 4) * v ^ 4)) +
        u ^ (Q - 4) * u ^ 8 := by ring
    _ ≤ K * (2 * (2 * (u ^ 4 * v ^ Q)) + D * (2 * v ^ Q)) + 2 * (u ^ 4 * v ^ Q) := by
      gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ (2 * K + 2) * D * v ^ Q by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
