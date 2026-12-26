module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Slot

/-! Extract one slot from the exponential series. An existing insertion
can absorb it, or one letter of the series supplies the other slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit even soup step soup_mark soup_shift soup_tsum soup_const_mul)

section

variable {I L : Type} [DecidableEq I] [Fintype L] (μ : L → I → ℕ) (ρ : L → ℝ≥0∞)

omit [Fintype L] in
theorem soup_drop (G : (I → ℕ) → ℝ≥0∞) (s : I) (m : I → ℕ) (hm : m s ≠ 0) :
    soup μ ρ (fun q => G (q - unit s)) m = soup μ ρ G (m - unit s) := by
  have hu : m - unit s + unit s = m := by
    funext y
    by_cases hy : y = s
    · subst y
      simpa [unit] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)
    · simp [unit, hy]
  have h := soup_shift (μ := μ) (ρ := ρ) (fun q => G (q - unit s)) (unit s) (m - unit s)
  have he (q : I → ℕ) : q + unit s - unit s = q := funext fun _ => Nat.add_sub_cancel _ _
  simp only [hu, he] at h
  exact h.symm

theorem soup_extract (G : (I → ℕ) → ℝ≥0∞) (s : I) (p : I → ℕ) :
    soup μ ρ (fun q => (q s : ℝ≥0∞) * G (q - unit s)) p =
      (p s : ℝ≥0∞) * soup μ ρ G (p - unit s) +
        ∑ l, ρ l * (μ l s : ℝ≥0∞) * soup μ ρ G (p + μ l - unit s) := by
  rw [soup_mark (ν := fun q : I → ℕ => (q s : ℝ≥0∞)) (fun _ _ => by simp)]
  apply congrArg₂ (· + ·)
  · by_cases hp : p s = 0
    · simp [hp]
    · rw [soup_drop μ ρ G s p hp]
  · unfold Stiffness.Spectator.step
    rw [soup_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [soup_const_mul, soup_shift (fun q => G (q - unit s))]
    by_cases hl : μ l s = 0
    · simp [hl]
    · rw [soup_drop μ ρ G s _ (by simp [hl])]

end

variable {N : ℕ+} {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

theorem paired_slot (p : Degree V) (c : Fin 3) (x : V) :
    paired A f (p + unit (c,x)) = (graph A).site x *
      (scalar (p (c,x) : ℝ≥0∞) * paired A f (p - unit (c,x)) +
        ∑ l, scalar (price A f l * (ends A l (c,x) : ℝ≥0∞)) *
          paired A f (p + ends A l - unit (c,x))) := by
  refine Weight.ext _ _ fun F => ?_
  have he (m : Degree V) :
      even (fun q => F (group q)) (m + unit (c,x)) = 2⁻¹ * ((m (c,x) : ℝ≥0∞) *
        even (fun q => F (unit x + group q)) (m - unit (c,x))) := by
    rw [even_mark]
    simp only [map_add, group_unit]
  rw [paired_read, ← soup_shift]
  simp only [he]
  rw [soup_const_mul, soup_extract, Chain.site, mul_assoc (scalar _), scalar_mul_read, point_mul_read]
  simp only [graph, add_read, scalar_mul_read, sum_read, paired_read]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
