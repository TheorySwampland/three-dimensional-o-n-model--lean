module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.ShellPlate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.ShellStrip

/-! The difference of the smooth cutoff and the potential of the planes, and its
current through the faces of a large cube, non-gaussianity/reconnect/flux.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Finset
open Infrared (step)
open Radial (lap rad square cutoff cutoff_one cutoff_zero cutoff_nonneg cutoff_le_one sq_rad_le
  square_le coord_sq_le_square step_apply natAbs_le_rad current face)

/-- The difference of the two potentials. -/
def drop (R : ℕ) (x : Site) : ℝ := cutoff R x / 2 - plate R x

variable {R : ℕ} {x : Site}

theorem drop_inner (hR : 0 < R) (h : 2 * rad x ≤ R) : drop R x = 0 := by
  have h1 : (2 * (rad x : ℝ)) ≤ R := by exact_mod_cast h
  rw [drop, cutoff_one (Nat.cast_pos.mpr hR), plate_one hR, sub_self]
  · have := natAbs_le_rad x 0
    omega
  · nlinarith [square_le x, Nat.cast_nonneg (α := ℝ) (rad x)]

theorem drop_far (hR : 0 < R) (h : 2 * R ≤ rad x) : drop R x = -plate R x := by
  have h1 := sq_rad_le h
  push_cast at h1
  rw [drop, cutoff_zero (Nat.cast_pos.mpr hR) (by linarith), zero_div, zero_sub]

theorem drop_side (hR : 0 < R) (h : 2 * R ≤ (x 0).natAbs) : drop R x = 0 := by
  rw [drop_far hR (h.trans (natAbs_le_rad x 0)), plate_zero h, neg_zero]

theorem abs_drop_le (hR : 0 < R) (x : Site) : |drop R x| ≤ 1 / 2 := by
  have h1 := cutoff_nonneg R x
  have h2 := cutoff_le_one R x
  have h3 := plate_nonneg R x
  have h4 := plate_le hR x
  rw [drop, abs_le]
  constructor <;> linarith

theorem lap_drop (R : ℕ) (x : Site) :
    lap (drop R) x = lap (fun y => cutoff R y / 2) x - lap (plate R) x := by
  simp only [lap, drop, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The faces carry a vanishing current. -/
theorem rim_bound (hR : 0 < R) {u : Site → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ x k, R ≤ 2 * rad x → |u (x + step k) - u x| ≤ b / (rad x : ℝ) ^ 2) {M : ℕ}
    (hM : 2 * R < M) (k : Fin 3) :
    ∑ x ∈ face k M, |current (drop R) u k x| ≤ 25 * (R * b) / M := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hside (x : Site) (hx : x ∈ face k M) : M ≤ (x k).natAbs ∧ M ≤ ((x + step k) k).natAbs := by
    have := (mem_filter.mp hx).2
    simp only [Pi.add_apply, step_apply, ite_true]
    omega
  by_cases hk : k = 0
  · subst hk
    refine (sum_eq_zero fun x hx => ?_).le.trans (by positivity)
    obtain ⟨h1, h2⟩ := hside x hx
    rw [current, drop_side hR (by omega), drop_side hR (by omega)]
    simp
  · have h0 (x : Site) : (x + step k) 0 = x 0 := by simp [step_apply, Ne.symm hk]
    have hcur (x : Site) (hx : x ∈ face k M) :
        |current (drop R) u k x| = plate R x * |u (x + step k) - u x| := by
      obtain ⟨h1, h2⟩ := hside x hx
      have h3 := natAbs_le_rad x k
      have h4 := natAbs_le_rad (x + step k) k
      rw [current, drop_far hR (by omega), drop_far hR (by omega), plate_congr (h0 x),
        ← abs_of_nonneg (plate_nonneg R x), ← abs_mul, ← abs_neg, abs_of_nonneg (plate_nonneg R x)]
      congr 1
      ring
    rw [sum_congr rfl hcur, ← sum_filter_of_ne (p := fun x => (x 0).natAbs ≤ 2 * R)]
    · have h5 : ∀ x ∈ (face k M).filter fun x => (x 0).natAbs ≤ 2 * R,
          plate R x * |u (x + step k) - u x| ≤ 1 / 2 * (b / (M:ℝ) ^ 2) := fun x hx => by
        have h1 := (hside x (mem_filter.mp hx).1).1.trans (natAbs_le_rad x k)
        refine mul_le_mul (plate_le hR x) ((hu x k (by omega)).trans ?_) (abs_nonneg _) (by norm_num)
        have h2 : (M:ℝ) ≤ rad x := Nat.cast_le.mpr h1
        gcongr
      refine (sum_le_card_nsmul _ _ _ h5).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_rim hR (by omega) hk) (by positivity)).trans
        (le_of_eq ?_)
      field_simp
      ring
    · intro x _ hx
      by_contra h
      exact hx (by rw [plate_zero (by omega), zero_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
