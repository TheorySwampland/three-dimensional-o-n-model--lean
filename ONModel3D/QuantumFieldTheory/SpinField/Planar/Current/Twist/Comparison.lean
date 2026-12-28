module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Screen

/-! An integer split of the actual cylinder. The centered portion has even
length between R and 2R. This allows the same charge estimate at an even
or odd radius without interpolating between dyadic radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian StatisticalMechanics
open Susceptibility.Ray (tilt)

def span (R : ℕ) : ℕ := 2 * (R - R / 2)

def position (R : ℕ) (t : ℤ) : ℕ := min (span R) ((t + R).toNat - R / 2)

def phase (R : ℕ) (μ : ℝ) (x : ↥(standardCylinder R)) : ℝ :=
  position R (x.val 0) * μ

def ends (R : ℕ) : ↥(standardCylinder R) → ℝ :=
  face _ R + face _ (-(R : ℤ))

def ratio (R : ℕ) (μ : ℝ) : ℝ :=
  let G := graph (standardCylinder R)
  tilt G.left G.right G.coupling (ends R)
    (fun e => phase R μ (G.right e) - phase R μ (G.left e))

/-- The logarithmic cost of the shorter aligned cylinder, with the
bulk contribution on the intervening section subtracted. -/
def endCost (R : ℕ) : ℝ :=
  Real.log (aligned (base R) (2 * (R / 2))) +
    span R * Real.log (height (base R) 0) - Real.log (aligned (base R) (2 * R))

def sectionGain (R : ℕ) (μ : ℝ) : ℝ :=
  Real.log (height (base R) μ) - Real.log (height (base R) 0)

theorem span_bounds (R : ℕ) : R ≤ span R ∧ span R ≤ 2 * R := by
  unfold span
  omega

theorem split_span (R : ℕ) : 2 * (R / 2) + span R = 2 * R := by
  unfold span
  omega

theorem phase_top (R : ℕ) (μ : ℝ) (x : ↥(standardCylinder R)) (hx : x.val 0 = R) :
    phase R μ x = span R * μ := by
  have ht : position R (x.val 0) = span R := by
    rw [position, hx]
    apply min_eq_left
    unfold span
    omega
  rw [phase, ht]

theorem phase_bottom (R : ℕ) (μ : ℝ) (x : ↥(standardCylinder R)) (hx : x.val 0 = -(R : ℤ)) :
    phase R μ x = 0 := by
  simp [phase, hx, position]

theorem ratio_pos (R : ℕ) (μ : ℝ) : 0 < ratio R μ := by
  have hn : ∀ x, 0 ≤ ends R x := fun x => add_nonneg (face_nonneg _ x) (face_nonneg _ x)
  apply zero_lt_one.trans_le
  apply (one_le_div (PhaseDiagram.XY.partition_pos _ _ _)).mpr
  refine FixedCenter.Large.Plane.partition_le_table _ ?_ _
  rintro (e|x)
  exacts [(graph (standardCylinder R)).nonneg e, hn x]

theorem lower (R : ℕ) (μ : ℝ) :
    (R * μ) ^ 2 * standardCurvature R / 2 ≤ Real.log (ratio R μ) := by
  refine le_trans ?_ (standard_le_gain (phase_top R μ) (phase_bottom R μ))
  rw [mul_pow, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (span_bounds R).1) 2) (sq_nonneg _)) (standard_nonneg _)) zero_le_two

/-- Separating the two costs makes the leading eigenfunction normalization
cancel before either comparison is used. -/
theorem log_ratio_upper {R : ℕ} {μ : ℝ}
    (he : ratio R μ * aligned (base R) (2 * R) =
      shifted (base R) (R / 2) (span R) μ) :
    Real.log (ratio R μ) ≤ endCost R + span R * sectionGain R μ := by
  have hm := he.trans_le (shifted_le (base R) μ (R / 2) (span R))
  have hv := height_pos (base R) μ
  have h := Real.log_le_log (mul_pos (ratio_pos R μ) (aligned_pos _ _)) hm
  rw [Real.log_mul (ratio_pos R μ).ne' (aligned_pos _ _).ne',
    Real.log_mul (pow_pos hv _).ne' (aligned_pos _ _).ne', Real.log_pow] at h
  unfold endCost sectionGain
  linarith only [h]

theorem standard_le_pressure {R : ℕ} {μ : ℝ} (hR : 1 ≤ R)
    (he : ratio R μ * aligned (base R) (2 * R) = shifted (base R) (R / 2) (span R) μ)
    (hw : sectionGain R μ ≤ (8 * R + 1 : ℝ) ^ 2 * pressure μ) :
    (R * μ) ^ 2 * standardCurvature R / 2 ≤
      endCost R + 162 * (R : ℝ) ^ 3 * pressure μ := by
  have h₁ : (span R : ℝ) ≤ 2 * R := by exact_mod_cast (span_bounds R).2
  have h₂ : 8 * (R : ℝ) + 1 ≤ 9 * R := by
    linarith only [(Nat.one_le_cast.mpr hR : (1 : ℝ) ≤ R)]
  have hg := pressure_nonneg μ
  refine ((lower R μ).trans (log_ratio_upper he)).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ span R * ((8 * R + 1 : ℝ) ^ 2 * pressure μ) :=
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ ≤ 2 * (R : ℝ) * ((9 * R) ^ 2 * pressure μ) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
