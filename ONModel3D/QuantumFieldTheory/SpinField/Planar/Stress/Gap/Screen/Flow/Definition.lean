module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent

/-!
# A compactly supported real angular current

The longitudinal factor is a forward difference. The two transverse
factors cut the current off between zero and twice the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- A smooth-step polynomial between two constant plateaus. -/
def p (r : ℕ) (n : ℤ) : ℝ :=
  if n ≤ 0 then 0 else if (r : ℤ) ≤ n then 1 else
    let t := (n : ℝ) / r
    t^2 * (3 - 2*t)

def b (r : ℕ) (n : ℤ) : ℝ := p r n - p r (n - (r : ℤ))

def coeff (r : ℕ) (i : Fin 3) (x : Site) : ℝ :=
  (p r (x i + 1) - p r (x i)) * ∏ j ∈ Finset.univ.erase i, b r (x j)

def J (r : ℕ) (i : Fin 3) : Observable :=
  fun σ => ∑ x ∈ box (2*r), coeff r i x * Current.bond betaChi i x σ

theorem p_zero (r : ℕ) {n : ℤ} (hn : n ≤ 0) : p r n = 0 := ite_eq_left hn

theorem p_one {r : ℕ} (hr : 0 < r) {n : ℤ} (hn : (r : ℤ) ≤ n) : p r n = 1 := by
  rw [p, ite_eq_right (by omega), ite_eq_left hn]

theorem p_bounds (r : ℕ) (n : ℤ) : 0 ≤ p r n ∧ p r n ≤ 1 := by
  unfold p
  split
  · exact ⟨le_rfl, zero_le_one⟩
  split
  · exact ⟨zero_le_one, le_rfl⟩
  rename_i hn hr
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : (n : ℝ) < r := by exact_mod_cast (show n < r by omega)
  have ht : 0 < (n : ℝ) / r := div_pos hp (hp.trans hq)
  have hu := (div_lt_one (hp.trans hq)).mpr hq
  dsimp only
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
  nlinarith only [mul_nonneg (sq_nonneg (1 - (n : ℝ)/r))
    (show 0 ≤ 1 + 2 * ((n : ℝ)/r) by positivity)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
