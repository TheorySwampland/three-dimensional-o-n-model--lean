module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Pair

/-!
# Double contact after smearing and stress normalization

The cutoff may vary with the resolution and need not be continuous.
The same constant works for all contact radii larger than or equal
to the physical coordinate half-width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice

/-- A common weight bound and common compact support over the finite
polarizations and all cutoffs of absolute value at most one. -/
theorem testWeight_window (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∃ L : Set (Config 2 (n+1)), ∃ U : ℝ, IsCompact L ∧ 0 ≤ U ∧
      ∀ (m : Config 2 (n+1) → ℝ) l b Y, |m Y| ≤ 1 → testWeight f A m l b Y ≠ 0 →
        Y ∈ L ∧ |testWeight f A m l b Y| ≤ U ∧ m Y ≠ 0 := by
  let I := (Fin n → Fin 2) × (Fin 3 × Fin 3)
  let V := fun u : I => testWeight f A (fun _ => 1) u.1 u.2
  have hc (u : I) : HasCompactSupport (V u) := compact_testWeight hf hA _ _ _
  have hU (u : I) : ∃ U : ℝ, ∀ Y, ‖V u Y‖ ≤ U :=
    (hc u).exists_bound_of_continuous (continuous_testWeight hA continuous_const f _ _)
  choose U hU' using hU
  obtain ⟨D, hD⟩ := Finite.exists_le U
  refine ⟨⋃ u, tsupport (V u), |D|, isCompact_iUnion fun u => (hc u).isCompact, abs_nonneg _, ?_⟩
  intro m l b Y hm hne
  have he : testWeight f A m l b Y = m Y * V (l,b) Y := by simp [V, testWeight]
  rw [he] at hne ⊢
  have hh := ne_zero_and_ne_zero_of_mul hne
  refine ⟨Set.mem_iUnion.mpr ⟨(l,b), subset_tsupport _ (Function.mem_support.mpr hh.2)⟩, ?_, hh.1⟩
  rw [abs_mul, ← Real.norm_eq_abs (V _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    ((hU' _ _).trans ((hD _).trans (le_abs_self _)))

/-- Rescale one angular sum by the prescribed stress power. -/
theorem scale_bound (t : Spacing) {X U Z : ℝ} (hX : |t.val ^ p * X| ≤ U * Z)
    (Δ B : ℝ) :
    |(-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) * X| ≤
      |(-(3 * Δ) / (8 * Real.pi * B)) * ((2 * Real.sqrt 2) ^ (2 * Δ - 3) / 2)| * U *
        (t.val ^ (2*Δ - 3 - p) * Z) := by
  let c := (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * Real.sqrt 2) ^ (2 * Δ - 3) / 2)
  have he : (-(3 * Δ) / (8 * Real.pi * B)) *
      ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) * X =
      c * (t.val ^ (2*Δ - 3 - p) * (t.val ^ p * X)) := by
    rw [← mul_assoc (2 : ℝ), Real.mul_rpow (by positivity) t.property.le,
      ← mul_assoc (t.val ^ _), ← Real.rpow_add t.property, sub_add_cancel]
    unfold c
    ring
  rw [he, abs_mul, abs_mul (t.val ^ (2*Δ - 3 - p)),
    abs_of_nonneg (Real.rpow_nonneg t.property.le _)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg t.property.le _)) (abs_nonneg c)).trans_eq
      (by unfold c; ring)

/-- The angular coefficients need no separate estimate. -/
theorem angular_bound {X : Fin 3 → Bool → Fin 2 → ℝ} {r C Z : ℝ}
    (hX : ∀ j s i, |r * X j s i| ≤ C * Z) (T : Tensor) :
    |r * ∑ j, ∑ s, weight T j s * ∑ i, X j s i| ≤
      (∑ j, ∑ s, |weight T j s| * ∑ _i : Fin 2, C) * Z := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [mul_left_comm, abs_mul, mul_assoc, Finset.mul_sum, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hX j s i)) (abs_nonneg _)

/-- A single finite-sum estimate for point words integrated either on
the lattice or in the continuum. -/
theorem sum_bound (Δ B p C : ℝ) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : Spacing) (u : ℝ), 0 ≤ u →
      ∀ X : (Fin n → Fin 2) → (Fin 3 × Fin 3) → Fin 3 → Bool → Fin 2 → ℝ,
        (∀ l b j s i, |t.val ^ p * X l b j s i| ≤ C * u ^ (6 - 2*p)) →
        |∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
          ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
            ∑ j, ∑ s, weight (Insertion.pair b) j s * ∑ i, X l b j s i| ≤
          D * (t.val ^ (2*Δ - 3 - p) * u ^ (6 - 2*p)) := by
  let c := (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * Real.sqrt 2) ^ (2 * Δ - 3) / 2)
  let D := ∑ _l : Fin n → Fin 2, ∑ b : Fin 3 × Fin 3, |c| *
    ∑ j, ∑ s, |weight (Insertion.pair b) j s| * ∑ _i : Fin 2, C
  refine ⟨|D|+1, by positivity, ?_⟩
  intro t u hu X hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
    (mul_nonneg (Real.rpow_nonneg t.property.le _) (Real.rpow_nonneg hu _)))
  unfold D
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact scale_bound t (angular_bound (hX l b) (Insertion.pair b)) Δ B

end Slice

/-- Two nearby spectators cost precisely the two localized rows in this
estimate. The radius `u` may be chosen after the lattice spacing. -/
theorem splitLattice_near_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), t.val ≤ u →
      ∀ (R : ℕ+) (m : Config 2 (n+1) → ℝ), (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → Slice.NearPair (d*u) Y) →
        |splitLattice ν Δ B z t R f A m| ≤ C * (t.val ^ (2*Δ - 3 - p) * u ^ (6 - 2*p)) := by
  obtain ⟨L, U, hL, hU, hw⟩ := Slice.testWeight_window hf hA
  obtain ⟨C, hC, hc⟩ := magneticPair_grid_near hν hS h hp hp' hL hd hU
  obtain ⟨D, hD, hsum⟩ := Slice.sum_bound Δ B p C n
  refine ⟨D, hD, ?_⟩
  filter_upwards [hc] with t ht u hu R m hm hn
  rw [splitLattice_eq_sum ν Δ B z t R hf hA m]
  apply hsum t u (t.property.trans_le hu).le
  intro l b j s i
  apply ht u hu R l j s i
  intro Y hY
  obtain ⟨h1, h2, h3⟩ := hw m l b Y (hm Y) hY
  exact ⟨h1, h2, hn Y h3⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
