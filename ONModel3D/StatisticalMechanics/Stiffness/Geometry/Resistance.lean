module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Sobolev
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder

/-! The Sobolev--Poincaré inequality when the energy is divided by a resistance
on every bond, continuity/road.md section 3 and
continuity/scalar-variance/shell.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n s : ℕ} {p : ℝ} {D : LatticeBond → ℝ} {E : ℝ}

/-- Slopes of a power below two in a cube, both averages normalized. -/
theorem slope_resistance (hD : ∀ e, 0 < D e) (hp : 0 < p) (hp' : p < 2) (hn : 0 < n)
    (u : Site → ℝ) :
    ((∑ e ∈ bondsIn (cube a n), slope u e ^ p) / (n:ℝ)^3) ^ (2/p) ≤
      ((∑ e ∈ bondsIn (cube a n), slope u e ^ 2 / D e) / (n:ℝ)^3) *
        ((∑ e ∈ bondsIn (cube a n), D e ^ (p/(2-p))) / (n:ℝ)^3) ^ ((2-p)/p) := by
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  rw [Real.div_rpow (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _) hc.le,
    Real.div_rpow (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hD e).le _) hc.le,
    div_mul_div_comm]
  have h : (n:ℝ)^3 * ((n:ℝ)^3)^((2-p)/p) = ((n:ℝ)^3)^(2/p) := by
    rw [show 2/p = 1 + (2-p)/p by field_simp; ring, Real.rpow_add hc, Real.rpow_one]
  rw [h]
  exact div_le_div_of_nonneg_right (resistance _ (fun e _ => slope_nonneg u e)
    (fun e _ => hD e) hp hp') (Real.rpow_nonneg hc.le _)

/-- The square form with the resistances to the power three halves. -/
theorem square_resistance (hD : ∀ e, 0 < D e) (hn : 0 < n) (u : Site → ℝ) :
    ∑ x ∈ cube a n, (u x - mean (cube a n) u)^2 ≤
      121 * (∑ e ∈ bondsIn (cube a n), slope u e ^ 2 / D e) *
        (∑ e ∈ bondsIn (cube a n), D e ^ (3/2:ℝ)) ^ (2/3:ℝ) := by
  have h := resistance (bondsIn (cube a n)) (fun e _ => slope_nonneg u e) (fun e _ => hD e)
    (p := 6/5) (by norm_num) (by norm_num)
  rw [show 2/(6/5:ℝ) = 5/3 by norm_num, show (6/5:ℝ)/(2-6/5) = 3/2 by norm_num,
    show (2-6/5:ℝ)/(6/5) = 2/3 by norm_num] at h
  rw [mul_assoc]
  exact (sobolev_square hn u).trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- The average resistance to the power three halves in a centred cube. -/
def load (D : LatticeBond → ℝ) (s : ℕ) : ℝ :=
  (∑ e ∈ bondsIn (box s), D e ^ (3/2:ℝ)) / (s:ℝ)^3

theorem load_nonneg (hD : ∀ e, 0 < D e) (s : ℕ) : 0 ≤ load D s :=
  div_nonneg (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hD e).le _) (by positivity)

/-- In a centred cube the variance is the energy over the side times the
average resistance, continuity/road.md section 3. -/
theorem box_variance (hD : ∀ e, 0 < D e) (hs : 0 < s) (u : Site → ℝ)
    (hE : ∑ e ∈ bondsIn (box s), slope u e ^ 2 / D e ≤ E) :
    mean (box s) (fun x => (u x - mean (box s) u)^2) ≤ 121 * (E / s) * load D s ^ (2/3:ℝ) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hc : (s:ℝ)^3 ≤ ((box s).card : ℝ) := by
    rw [box_eq_cube, cube_card_real]
    push_cast
    exact pow_le_pow_left₀ hs'.le (by linarith) 3
  have hE₀ : 0 ≤ ∑ e ∈ bondsIn (box s), slope u e ^ 2 / D e :=
    Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hD e).le
  have hL := load_nonneg hD s
  have hS : ∑ e ∈ bondsIn (box s), D e ^ (3/2:ℝ) = (s:ℝ)^3 * load D s := by
    rw [load]
    field_simp
  have h : ∑ x ∈ box s, (u x - mean (box s) u)^2 ≤ 121 * E * (s^2 * load D s ^ (2/3:ℝ)) := by
    have h := square_resistance (a := fun _ => -(s:ℤ)) (n := 2*s+1) hD (by omega) u
    rw [← box_eq_cube, hS, Real.mul_rpow (by positivity) hL, ← Real.rpow_natCast,
      ← Real.rpow_mul hs'.le, show ((3:ℕ):ℝ)*(2/3) = (2:ℕ) by norm_num, Real.rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num))
      (by positivity))
  rw [mean]
  calc _ ≤ 121 * E * (s^2 * load D s ^ (2/3:ℝ)) / (s:ℝ)^3 :=
        (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (hE₀.trans hE))
            (by positivity)) (by positivity) hc)
    _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
