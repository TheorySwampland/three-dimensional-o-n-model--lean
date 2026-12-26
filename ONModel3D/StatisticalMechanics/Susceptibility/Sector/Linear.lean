module

public import ONModel3D.StatisticalMechanics.Susceptibility.Sector.Mode

/-! Single-site lower bounds with arbitrary linear slope in the absolute
tilt, as needed after the section cut in density-energy.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector

open FixedCenter.Large.Charge
open Stiffness.Slab (Plate fieldPotential)

variable {N : ℕ+} {i j : Fin N}

/-- An arbitrary fixed integer charge at the singleton has a uniformly bounded
cost above a positive lower inverse temperature. -/
theorem log_lower (hij : i ≠ j) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ c : ℝ, ∀ β ≥ b, ∀ t : ℝ, c + n * |t| ≤ Pressure.sectionLog β hij 0 t 1 := by
  let s := size (plane hij) ((0 : Plate 1), i) n
  let a := ((n.factorial : ℝ))⁻¹ * ((b/2)^n * s)
  have hs : 0 < s := size_pos hij 0 n
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Real.log a, ?_⟩
  intro β hβ t
  have h := singleton_lower hij (hb.le.trans hβ) t n
  have h1 : a * Real.exp (n * |t|) ≤
      level β (fun _ : Plate 1 => (plane hij).turn) (fun _ => t) (fieldPotential β i 0 1) := by
    refine le_trans ?_ h
    have hp : (b/2 * Real.exp |t|)^n ≤ (β/2 * Real.exp |t|)^n :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp hs.le) (by positivity))
    rw [Real.exp_natCast_mul, mul_pow]
    unfold a
    ring
  have hl := Real.log_le_log (mul_pos ha (Real.exp_pos _)) h1
  rw [Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
  simpa only [Pressure.sectionLog, Nat.cast_one, one_pow, div_one] using hl

/-- The singleton lower bound is uniform over the specified inverse-temperature
interval and all real tilts. -/
theorem linear (hij : i ≠ j) {b B : ℝ} (hb : 0 < b) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc b B, ∀ t : ℝ,
      D * |t| - C ≤ Pressure.sectionLog β hij 0 t 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt D
  obtain ⟨c, hc⟩ := log_lower hij hb n
  refine ⟨1 + |c|, by positivity, ?_⟩
  intro β hβ t
  refine le_trans ?_ (hc β hβ.1 t)
  linarith only [neg_le_abs c, mul_le_mul_of_nonneg_right hn.le (abs_nonneg t)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector
end
