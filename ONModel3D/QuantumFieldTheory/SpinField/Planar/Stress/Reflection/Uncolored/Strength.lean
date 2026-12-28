module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Partition

/-!
# Interaction strengths with fixed boundary coordinates

Inside the observed set the fixed coordinate replaces the radius.
Elsewhere the radius is the square root of the squared amplitude.
A second family of terms is reserved for a vertical field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (S : Finset V) (x y : E → V) {J : E → ℝ}

/-- Remove the fluctuating amplitudes at observed sites. -/
def cap (u : V → I) (i : V) : I := if i ∈ S then 1 else u i

theorem continuous_cap : Continuous (cap S) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [cap, ite_eq_left hi]
    exact continuous_const
  · simp only [cap, ite_eq_right hi]
    exact continuous_apply _

theorem cap_mono : Monotone (cap S) := by
  intro u v h i
  by_cases hi : i ∈ S
  · simp [cap, hi]
  · simpa only [cap, ite_eq_right hi] using h i

theorem cap_inf (u v : V → I) : cap S (u ⊓ v) = cap S u ⊓ cap S v := by
  funext i
  by_cases hi : i ∈ S <;> simp [cap, hi]

theorem cap_sup (u v : V → I) : cap S (u ⊔ v) = cap S u ⊔ cap S v := by
  funext i
  by_cases hi : i ∈ S <;> simp [cap, hi]

def coeff (a : V → ℝ) (i : V) : ℝ := if i ∈ S then a i else 1

def factor (a : V → ℝ) (e : E) : ℝ := coeff S a (x e) * coeff S a (y e)

def edges (J : E → ℝ) (a : V → ℝ) : Coupling V (E ⊕ V) :=
  fun u => Sum.elim (fun e => bondStrength x y J (cap S u) e * factor S x y a e) 0

theorem continuous_edges (J : E → ℝ) (a : V → ℝ) :
    Continuous (edges S x y J a) := by
  refine continuous_pi fun e => ?_
  cases e with
  | inl e =>
    exact ((continuous_apply e).comp
      ((continuous_bondStrength x y J).comp (continuous_cap S))).mul_const _
  | inr i => exact continuous_const

theorem coeff_nonneg {a : V → ℝ} (ha : 0 ≤ a) (i : V) : 0 ≤ coeff S a i :=
  ite_nonneg (ha i) zero_le_one

theorem factor_nonneg {a : V → ℝ} (ha : 0 ≤ a) (e : E) : 0 ≤ factor S x y a e :=
  mul_nonneg (coeff_nonneg S ha _) (coeff_nonneg S ha _)

theorem factor_one (e : E) : factor S x y 1 e = 1 := by simp [factor, coeff]

theorem factor_abs_le {a : V → ℝ} (ha : ∀ i, |a i| ≤ 1) (e : E) :
    |factor S x y a e| ≤ 1 := by
  have hc (i) : |coeff S a i| ≤ 1 := by
    by_cases hi : i ∈ S
    · simpa [coeff, hi] using ha i
    · simp [coeff, hi]
  rw [factor, abs_mul]
  exact (mul_le_mul (hc _) (hc _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem factor_zero_le {a : V → ℝ} (ha : 0 ≤ a) (e : E) :
    factor S x y 0 e ≤ factor S x y a e := by
  have hc (i) : coeff S 0 i ≤ coeff S a i := by
    by_cases hi : i ∈ S
    · simpa [coeff, hi] using ha i
    · simp [coeff, hi]
  exact mul_le_mul (hc _) (hc _) (coeff_nonneg S le_rfl _) (coeff_nonneg S ha _)

theorem edges_ferromagnetic (hJ : 0 ≤ J) {a : V → ℝ} (ha : 0 ≤ a) :
    Ferromagnetic (edges S x y J a) := by
  refine ⟨⟨continuous_edges _ _ _ _ _, ?_, ?_⟩, ?_⟩
  · intro u e
    cases e with
    | inl e => exact mul_nonneg (bondStrength_nonneg x y hJ _ _) (factor_nonneg S x y ha e)
    | inr i => exact le_rfl
  · intro u v h e
    cases e with
    | inl e =>
      exact mul_le_mul_of_nonneg_right
        (monotone_bondStrength x y hJ (cap_mono S h) e) (factor_nonneg S x y ha e)
    | inr i => exact le_rfl
  · intro u v e
    cases e with
    | inr i => exact le_rfl
    | inl e =>
      simp only [Pi.sub_apply, edges, Sum.elim_inl, cap_inf, cap_sup, ← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (bondStrength_lattice x y hJ (cap S u) (cap S v) e) (factor_nonneg S x y ha e)

theorem edges_dominated (hJ : 0 ≤ J) {a : V → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    Dominated (edges S x y J 1) (edges S x y J a) := by
  refine ⟨continuous_edges _ _ _ _ _, ?_, ?_⟩
  · intro u e
    cases e with
    | inr i => exact (abs_zero (α := ℝ)).le
    | inl e =>
      have hp := bondStrength_nonneg x y hJ (cap S u) e
      simp only [edges, Sum.elim_inl, factor_one, mul_one, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (factor_abs_le S x y ha _)
  · intro u v h e
    cases e with
    | inr i => simp [edges]
    | inl e =>
      have hp := sub_nonneg.mpr (monotone_bondStrength x y hJ (cap_mono S h) e)
      simp only [edges, Sum.elim_inl, factor_one, mul_one, ← sub_mul, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (factor_abs_le S x y ha _)

theorem edges_increased (hJ : 0 ≤ J) {a : V → ℝ} (ha : 0 ≤ a) :
    Increased (edges S x y J 0) (edges S x y J a) := by
  refine ⟨continuous_edges _ _ _ _ _, ?_, ?_⟩
  · intro u e
    cases e with
    | inr i => exact le_rfl
    | inl e =>
      exact mul_le_mul_of_nonneg_left (factor_zero_le S x y ha e)
        (bondStrength_nonneg x y hJ _ e)
  · intro u v h e
    cases e with
    | inr i => exact le_rfl
    | inl e =>
      simp only [Pi.sub_apply, edges, Sum.elim_inl, ← sub_mul]
      exact mul_le_mul_of_nonneg_left (factor_zero_le S x y ha e)
        (sub_nonneg.mpr (monotone_bondStrength x y hJ (cap_mono S h) e))

/-- Auxiliary nonnegative field on the sites used for pinning. -/
def source (E : Type) (T : Finset V) (t : ℝ) : Coupling V (E ⊕ V) :=
  fun u => Sum.elim 0 fun i => if i ∈ T then t * radius u i else 0

theorem source_increasing (E : Type) (T : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    Increasing (source E T t) := by
  refine ⟨continuous_pi fun e => ?_, ?_, ?_⟩
  · cases e with
    | inl _ => exact continuous_const
    | inr i =>
      by_cases hi : i ∈ T
      · simp only [source, Sum.elim_inr, ite_eq_left hi]
        exact (continuous_radius i).const_mul t
      · simp only [source, Sum.elim_inr, ite_eq_right hi]
        exact continuous_const
  · intro u e
    cases e with
    | inl _ => exact le_rfl
    | inr i => exact ite_nonneg (mul_nonneg ht (radius_nonneg _ _)) le_rfl
  · intro u v e b
    cases b with
    | inl _ => exact le_rfl
    | inr i =>
      by_cases hi : i ∈ T
      · simp only [source, Sum.elim_inr, ite_eq_left hi]
        exact mul_le_mul_of_nonneg_left (radius_mono e i) ht
      · simp [source, hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
