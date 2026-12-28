module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid

/-!
# Choice of a single sparse averaging scale
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

variable {q C : ℝ}

def Small (q C : ℝ) (d : ℕ) : Prop :=
  (4 * (width d : ℝ) ^ q)^6 * (C + C^2) ≤ count d ^ 5

/-- The number of cells is cubic, the moment is sixth order and the
one-active-site bound saves five powers of the number of cells. -/
theorem exists_small (hC : 0 < C) (hq : q < 5/2) : ∃ d, Small q C d := by
  let p := 15 - q * (6 : ℕ)
  let A := (4 * (64:ℝ)^q)^6 * (C + C^2)
  have hp : 0 < p := by unfold p; push_cast; linarith
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (A ^ p⁻¹)
  let m := 2 * (d:ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  have he : (width d : ℝ) = 64 * m := by unfold width m; push_cast; rfl
  have h : A ≤ m^p :=
    (Real.rpow_inv_le_iff_of_pos hA hm.le hp).mp
      (hd.le.trans (by unfold m; linarith [Nat.cast_nonneg (α := ℝ) d]))
  refine ⟨d, ?_⟩
  rw [Small,he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 64) hm.le,count_eq]
  calc
    _ = A * m^(q * (6 : ℕ)) := by rw [Real.rpow_mul_natCast hm.le]; unfold A; ring
    _ ≤ m^p * m^(q * (6 : ℕ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hm.le _)
    _ = (m^3)^5 := by
      rw [← Real.rpow_add hm,show p + q * (6 : ℕ) = ((15 : ℕ) : ℝ) by
        unfold p; push_cast; ring, Real.rpow_natCast]
      ring

/-- Choose a gap threshold so the translation error takes at most
a quarter of the inductive estimate. -/
theorem threshold (q : ℝ) (d k : ℕ) : ∃ b : ℕ, k ≤ b ∧ 8 * width d ≤ b ∧
    4 * (3 * rate * width d) * (3:ℝ)^q ≤ b := by
  obtain ⟨l,hl⟩ := exists_nat_gt (4 * (3 * rate * width d) * (3:ℝ)^q)
  exact ⟨max l (max k (8*width d)), by omega, by omega,
    hl.le.trans (Nat.cast_le.mpr (le_max_left _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
