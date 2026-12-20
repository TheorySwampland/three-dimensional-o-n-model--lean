module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeCoupling

/-! Amplitude-dependent couplings with a common field direction and
positive single-site weights. See embedding/association/rank.md and
continuity/small.md, lines 35–37 and 68–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} (x y : E → V)

/-- The second summand indexes couplings to the fixed field direction. -/
def strength (J : E → ℝ) (h : V → ℝ) (u : V → I) : E ⊕ V → ℝ :=
  Sum.elim (bondStrength x y J u) (fun v => h v * radius u v)

theorem continuous_strength (J : E → ℝ) (h : V → ℝ) : Continuous (strength x y J h) := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl e => exact (continuous_apply e).comp (continuous_bondStrength x y J)
  | inr v => exact continuous_const.mul (continuous_radius v)

variable {J : E → ℝ} {h : V → ℝ}

theorem strength_nonneg (hJ : 0 ≤ J) (hh : 0 ≤ h) (u : V → I) :
    0 ≤ strength x y J h u := by
  rintro (e | v)
  · exact bondStrength_nonneg x y hJ u e
  · exact mul_nonneg (hh v) (radius_nonneg u v)

theorem monotone_strength (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    Monotone (strength x y J h) := by
  rintro u v huv (e | i)
  · exact monotone_bondStrength x y hJ huv e
  · exact mul_le_mul_of_nonneg_left (radius_mono huv i) (hh i)

theorem strength_lattice (hJ : 0 ≤ J) (hh : 0 ≤ h) (u v : V → I) :
    strength x y J h u - strength x y J h (u ⊓ v) ≤
      strength x y J h (u ⊔ v) - strength x y J h v := by
  rintro (e | i)
  · exact bondStrength_lattice x y hJ u v e
  · simp only [Pi.sub_apply, strength, Sum.elim_inr, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hh i)
    simp only [radius, Pi.inf_apply, Pi.sup_apply]
    rcases le_total (u i) (v i) with hi | hi
    · rw [inf_eq_left.mpr hi, sup_eq_right.mpr hi, sub_self, sub_self]
    · rw [inf_eq_right.mpr hi, sup_eq_left.mpr hi]

theorem blockPartition_of_strength (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {Z : (E ⊕ V → ℝ) → ℝ} (hZc : Continuous Z) (hZp : ∀ A, 0 < Z A)
    (hZl : ∀ {L A B U : E ⊕ V → ℝ}, 0 ≤ L → L ≤ A → L ≤ B → A - L ≤ U - B →
      Z A * Z B ≤ Z L * Z U) :
    BlockPartition (fun u => Z (strength x y J h u)) := by
  refine ⟨hZc.comp (continuous_strength x y J h), fun _ => hZp _, fun u v => ?_⟩
  exact hZl (strength_nonneg x y hJ hh _) (monotone_strength x y hJ hh inf_le_left)
    (monotone_strength x y hJ hh inf_le_right) (strength_lattice x y hJ hh u v)

/-- Each single-site factor preserves the lattice identity exactly.
Several factors may read the same coordinate. -/
theorem blockPartition_mul_weights {T : Type*} [Fintype T] {Z : (V → I) → ℝ}
    (hZ : BlockPartition Z) (i : T → V) (W : T → I → ℝ)
    (hc : ∀ t, Continuous (W t)) (hp : ∀ t a, 0 < W t a) :
    BlockPartition (fun u => Z u * ∏ t, W t (u (i t))) := by
  refine ⟨hZ.continuous.mul (continuous_finsetProd _ fun t _ =>
    (hc t).comp (continuous_apply (i t))), fun u =>
      mul_pos (hZ.pos u) (Finset.prod_pos fun t _ => hp t _), ?_⟩
  intro u v
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Z (u ⊓ v)), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine mul_le_mul (hZ.lattice u v) (le_of_eq (Finset.prod_congr rfl ?_))
    (Finset.prod_nonneg fun t _ => (mul_pos (hp t _) (hp t _)).le)
    (mul_pos (hZ.pos _) (hZ.pos _)).le
  intro t _
  rw [Pi.inf_apply, Pi.sup_apply]
  rcases le_total (u (i t)) (v (i t)) with ht | ht
  · rw [inf_eq_left.mpr ht, sup_eq_right.mpr ht]
  · rw [inf_eq_right.mpr ht, sup_eq_left.mpr ht, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
