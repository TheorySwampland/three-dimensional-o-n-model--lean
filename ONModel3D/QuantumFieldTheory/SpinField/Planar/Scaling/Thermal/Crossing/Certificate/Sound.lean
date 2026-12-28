module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.High

/-! Soundness of the finite sign tests. Each channel has 4 × 11 × 12²
coefficients for the individual spins and 78 × 12 for the unbounded range.
Together the three channels require 21,816 nonvacuum checks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

private theorem low_eq (d : ℕ) (g : Sector) (l : ℕ) :
    (low d g l : ℝ) = 20 * floorEnergy d g l := by
  unfold low floorEnergy
  split <;> push_cast <;> ring

theorem Checked.nonneg {C : Table} {h d l : ℕ} {g : Sector} {E Δ : ℝ}
    (hc : Checked C h d g) (hh : 10 < h) (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20)
    (hp : l % 2 = g.parity) (hE : floorEnergy d g l ≤ E) :
    0 ≤ polynomial C Δ E l := by
  rcases le_or_gt (8 + g.parity) l with hl | hl
  · have h₀ : l ≠ 0 := by omega
    simp only [floorEnergy, h₀, false_and, ite_false] at hE
    exact high_nonneg hc.high (by exact_mod_cast hl) hE hh h₁ h₂
  have hf := hc.fixed (l/2) (by omega)
  unfold small at hf
  rw [show g.parity + 2 * (l/2) = l by omega] at hf
  refine (fixed_pos hf ?_ hh h₁ h₂).le
  rw [low_eq]
  exact mul_le_mul_of_nonneg_left hE (by norm_num)

/-- Transfer a certified integer polynomial to the original crossing
functional using the positive denominator of the angular moments. -/
theorem sound (i : Fin 5)
    (hc : ∀ g, Checked (coeff i g) (upper i) (cut i) g)
    (he : ∀ (g : Sector) (Δ E : ℝ) (l : ℕ), polynomial (coeff i g) Δ E (l:ℝ) =
      ((4:ℝ)^11 * Nat.factorial 11) * combine (data i) g Δ E l) :
    Valid (data i) (upper i) (cut i) := by
  have hh : 10 < upper i := by unfold upper; omega
  have hs : 0 < (4:ℝ)^11 * Nat.factorial 11 :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  refine ⟨admissible i, ?_, ?_⟩
  · intro Δ h₁ h₂
    have hv := vacuum_pos ((hc .singlet).vacuum rfl) hh h₁ h₂
    apply pos_of_mul_pos_right _ hs.le
    rw [← he]
    simpa only [Nat.cast_zero] using hv
  · intro g Δ E l h₁ h₂ hp hE
    have ht := (hc g).nonneg hh h₁ h₂ hp hE
    rw [he] at ht
    exact nonneg_of_mul_nonneg_right ht hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
