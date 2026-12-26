module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Drive

/-! One-site radial comparison, disorder/average.md (5). All weakened
systems obey the same local bound and zero radii are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {q : V → ℝ} {L : ℝ}

omit [Fintype V] in
theorem weaken_limited (h : R.Limited L) (hq : q ≤ 1) : (R.weaken q).Limited L := by
  intro x
  refine le_trans (add_le_add ?_ ?_) (h x)
  · refine Finset.sum_le_sum fun e _ => ?_
    change (if R.u e = x ∨ R.v e = x then R.base.weaken q e else 0) ≤ _
    split
    · exact (R.base.weaken_mono hq e).trans_eq (by rw [R.base.weaken_one]; rfl)
    · exact le_rfl
  · exact mul_le_of_le_one_right (R.field x) (Real.sqrt_le_one.mpr (hq x))

theorem exists_scale {r t : ℝ} (ht : t ≤ r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Real.sqrt t = s * Real.sqrt r := by
  have h := Real.sqrt_le_sqrt ht
  rcases (Real.sqrt_nonneg r).eq_or_lt with h0 | hp
  · have hz := (le_antisymm (h.trans_eq h0.symm) (Real.sqrt_nonneg t))
    exact ⟨0, le_rfl, zero_le_one, by rw [hz, zero_mul]⟩
  exact ⟨Real.sqrt t / Real.sqrt r, div_nonneg (Real.sqrt_nonneg _) hp.le,
    (div_le_one hp).mpr h, (div_mul_cancel₀ _ hp.ne').symm⟩

omit [Fintype V] [Fintype E] in
theorem weaken_taper (x : V) {s t : ℝ} (hs : 0 ≤ s)
    (he : Real.sqrt t = s * Real.sqrt (q x)) :
    R.weaken (Function.update q x t) = (R.weaken q).taper x s hs := by
  have hJ : R.base.weaken (Function.update q x t) =
      fun e => if R.u e = x ∨ R.v e = x then s * R.base.weaken q e else R.base.weaken q e := by
    funext e
    have h := R.off e
    by_cases hl : R.u e = x
    · have hr : R.v e ≠ x := fun hv => h (hl.trans hv.symm)
      simp [Bridge.Graph.weaken, base, hl, hr, he]
      ring
    by_cases hr : R.v e = x
    · simp [Bridge.Graph.weaken, base, hl, hr, he]
      ring
    simp [Bridge.Graph.weaken, base, hl, hr]
  have hf : (fun y => R.f y * Real.sqrt (Function.update q x t y)) =
      fun y => if y = x then s * (R.f y * Real.sqrt (q y)) else R.f y * Real.sqrt (q y) := by
    funext y
    by_cases hy : y = x
    · simp [hy, he, mul_left_comm]
    · simp [hy]
  simp only [weaken, taper]
  congr

/-- The gain in the field reading between two tables differing at x is at
most a constant times the original second charge at x. -/
theorem drop (h : R.Limited L) : R.Drop (4 * Degree.allowance L 1) := by
  intro x q _ hq t ht
  obtain ⟨s, hs, hs', he⟩ := exists_scale ht.2
  rw [B, B, R.weaken_taper x hs he]
  refine ((R.weaken q).taper_drop x hs hs').trans ?_
  have hd := (R.weaken q).drive_bound (R.weaken_limited h hq) x
  linarith only [hd]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
