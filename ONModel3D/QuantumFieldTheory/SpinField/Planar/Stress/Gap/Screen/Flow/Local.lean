module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Reflect

/-!
# Two color reversals and finite support of the angular current
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics Stiffness PhaseDiagram
open scoped InnerProductSpace

theorem generator_eq : Current.generator = basicRotation (N := 2) 0 1 := by
  ext1 v
  rw [Generator.basicRotation_apply]
  rfl

theorem generator_flip (a : Fin (2 : ℕ+)) (x : SpinSpace 2) :
    Current.generator (Generator.flip (N := 2) a x) = -Generator.flip (N := 2) a (Current.generator x) := by
  have he : Generator.sign (N := 2) a 0 * Generator.sign (N := 2) a 1 = -1 := by
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · change (-1:ℝ) * 1 = -1
      exact mul_one _
    · change (1:ℝ) * -1 = -1
      exact one_mul _
  have h := congrArg (fun T : SpinSpace 2 →L[ℝ] SpinSpace 2 => T (Generator.flip (N := 2) a x))
    (Generator.conjugate_flip (N := 2) a 0 1)
  rw [he] at h
  simp only [Generator.conjugate_apply, LinearIsometryEquiv.symm_apply_apply,
    smul_apply, neg_one_smul] at h
  rw [generator_eq, h, neg_neg]

theorem bond_flip (β : ℝ) (i : Fin 3) (x : Site) (a : Fin (2 : ℕ+)) (σ : SpinConfiguration 2) :
    Current.bond β i x (rotateSpin (N := 2) (Generator.flip (N := 2) a) ∘ σ) = -Current.bond β i x σ := by
  let U := Generator.flip (N := 2) a
  change β * ⟪Current.generator (U (σ x).val), U (σ (x + Pi.single i 1)).val⟫_ℝ = _
  rw [generator_flip, inner_neg_left, U.inner_map_map, mul_neg]
  rfl

theorem J_flip (r : ℕ) (i : Fin 3) (a : Fin (2 : ℕ+)) (σ : SpinConfiguration 2) :
    J r i (rotateSpin (N := 2) (Generator.flip (N := 2) a) ∘ σ) = -J r i σ := by
  simp only [J, bond_flip, mul_neg, Finset.sum_neg_distrib]

theorem J_continuous (r : ℕ) (i : Fin 3) : Continuous (J r i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul Generator.continuous_current

theorem coeff_zero (i : Fin 3) (x : Site) : coeff 0 i x = 0 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  rw [coeff, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    (show b 0 (x j) = 0 by simp [b]), mul_zero]

theorem coeff_long {r : ℕ} {i : Fin 3} {x : Site} (h : coeff r i x ≠ 0) :
    0 ≤ x i ∧ x i < r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he => h (he ▸ coeff_zero i x))
  constructor
  · by_contra! ha
    exact h (by rw [coeff, p_zero r (by omega : x i + 1 ≤ 0), p_zero r ha.le,
      sub_self, zero_mul])
  · by_contra! ha
    exact h (by rw [coeff, p_one hr (by omega : (r:ℤ) ≤ x i + 1), p_one hr ha,
      sub_self, zero_mul])

theorem stop_mem_box {r : ℕ} {i : Fin 3} {x : Site} (hx : x ∈ box (2*r))
    (h : coeff r i x ≠ 0) : x + Pi.single i 1 ∈ box (2*r) := by
  refine Fintype.mem_piFinset.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    have hh := coeff_long h
    rw [Pi.add_apply, Pi.single_eq_same]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
    exact Fintype.mem_piFinset.mp hx j

theorem J_dependsOn (r : ℕ) (i : Fin 3) : DependsOn (J r i) (box (2*r) : Set Site) := by
  intro σ τ he
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h : coeff r i x = 0
  · rw [h, zero_mul, zero_mul]
  rw [Current.bond, Current.bond, current, current, he _ hx, he _ (stop_mem_box hx h)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
