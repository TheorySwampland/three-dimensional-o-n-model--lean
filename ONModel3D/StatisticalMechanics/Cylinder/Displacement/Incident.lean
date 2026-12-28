module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Joint

/-! Deleting one spin from the finite Gibbs density by a bounded local factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

structure Control (J : V → V → ℝ) (H : V → SpinSpace N) (D : ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  nonneg : ∀ i j, 0 ≤ J i j
  row : ∀ i, (∑ j, J i j) + ‖H i‖ ≤ D
  positive : 0 < D

def incident (J : V → V → ℝ) (H : V → SpinSpace N) (i : V) (σ : V → Spin N) :=
  (∑ j, J i j * ⟪(σ i).val,(σ j).val⟫_ℝ) + ⟪H i,(σ i).val⟫_ℝ

def remove (J : V → V → ℝ) (H : V → SpinSpace N) (i : V) (σ : V → Spin N) :=
  Real.exp (-incident J H i σ)

def starSet (J : V → V → ℝ) (i : V) :=
  Finset.univ.filter fun j => j = i ∨ J i j ≠ 0

omit [DecidableEq V] in
theorem abs_incident (h : Control J H D) (i : V) (σ : V → Spin N) :
    |incident J H i σ| ≤ D := by
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans (h.row i))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (h.nonneg i j)]
    exact mul_le_of_le_one_right (h.nonneg i j)
      (by simpa [norm_eq_of_mem_sphere] using
        (norm_inner_le_norm (𝕜 := ℝ) (σ i).val (σ j).val))
  · simpa [norm_eq_of_mem_sphere] using (norm_inner_le_norm (𝕜 := ℝ) (H i) (σ i).val)

omit [DecidableEq V] in
theorem continuous_remove (J : V → V → ℝ) (H : V → SpinSpace N) (i : V) :
    Continuous (remove J H i) := by
  unfold remove incident
  fun_prop

omit [DecidableEq V] in
theorem remove_bounds (h : Control J H D) (i : V) (σ : V → Spin N) :
    Real.exp (-D) ≤ remove J H i σ ∧ |remove J H i σ| ≤ Real.exp D := by
  rw [remove,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,Real.exp_le_exp]
  have he := abs_le.mp (abs_incident h i σ)
  exact ⟨neg_le_neg he.2,neg_le.mp he.1⟩

theorem mem_star {i j : V} : j ∈ starSet J i ↔ j=i ∨ J i j ≠ 0 := by simp [starSet]

theorem remove_reads (J : V → V → ℝ) (H : V → SpinSpace N) (i : V) :
    DependsOn (remove J H i) (starSet J i : Set V) := by
  intro σ τ he
  have hi := he i (mem_star.mpr (.inl rfl))
  rw [remove,remove,incident,incident,hi]
  refine congrArg Real.exp <| congrArg Neg.neg <| congrArg (· + _) <|
    Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : J i j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [he j (mem_star.mpr (.inr hj))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
