module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.Max

/-! The rank of the small rows of an affine table and its logarithmic
integral, positive/rankgraph.md, the position table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position

open MeasureTheory Module
open scoped Finset

variable {ι m : Type} [Fintype ι]


/-- The value of the row `k` of the table at the integer point `x`. -/
def value (ℓ : m → ι → ℤ) (c : m → ℝ) (x : ι → ℤ) (k : m) : ℝ := ((∑ i, ℓ k i * x i : ℤ) : ℝ) + c k

omit [Fintype ι] in
/-- The linear part of the row `k`. -/
def linear (ℓ : m → ι → ℤ) (k : m) : ι → ℝ := fun i => ℓ k i

/-- The rank of the linear parts of the rows of size at most `w` at `x`. -/
def rankAt (ℓ : m → ι → ℤ) (c : m → ℝ) (x : ι → ℤ) (w : ℝ) : ℕ :=
  finrank ℝ (Submodule.span ℝ (linear ℓ '' {k | |value ℓ c x k| ≤ w}))

/-- The logarithmic integral of the rank over the scales up to `R`. -/
def energy (ℓ : m → ι → ℤ) (c : m → ℝ) (R : ℝ) (x : ι → ℤ) : ℝ :=
  ∫ w in (1:ℝ)..R, (rankAt ℓ c x w : ℝ) / w

theorem rankAt_mono (ℓ : m → ι → ℤ) (c : m → ℝ) (x : ι → ℤ) : Monotone (rankAt ℓ c x) := by
  intro w w' h
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun k hk => le_trans hk h))

theorem rankAt_le (ℓ : m → ι → ℤ) (c : m → ℝ) (x : ι → ℤ) (w : ℝ) :
    rankAt ℓ c x w ≤ Fintype.card ι := by
  simpa [rankAt] using Submodule.finrank_le (Submodule.span ℝ (linear ℓ '' {k | |value ℓ c x k| ≤ w}))

theorem rankAt_integrable (ℓ : m → ι → ℤ) (c : m → ℝ) (x : ι → ℤ) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable (fun w => (rankAt ℓ c x w : ℝ) / w) volume a b := by
  have hm : Monotone fun w => (rankAt ℓ c x w : ℝ) := fun _ _ h =>
    Nat.cast_le.mpr (rankAt_mono ℓ c x h)
  simp only [div_eq_mul_inv]
  refine hm.intervalIntegrable.mul_continuousOn ?_
  refine continuousOn_inv₀.mono fun w hw => ?_
  rw [Set.uIcc_of_le hab] at hw
  exact (lt_of_lt_of_le one_pos (ha.trans hw.1)).ne'

omit [Fintype ι] in
/-- The rows chosen greedily by size are independent and span the small rows at every scale. -/
theorem exists_greedy (v : m → ι → ℝ) (f : m → ℝ) (T : Finset m) :
    ∃ S ⊆ T, LinearIndepOn ℝ v (S : Set m) ∧ ∀ w, v '' {k | k ∈ T ∧ f k ≤ w} ⊆
      Submodule.span ℝ (v '' {k | k ∈ S ∧ f k ≤ w}) := by
  classical
  induction T using Finset.induction_on_max_value f with
  | empty => exact ⟨∅, le_rfl, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨S, hS, hi, hspan⟩ := ih
    by_cases hv : v a ∈ Submodule.span ℝ (v '' (S : Set m))
    · refine ⟨S, hS.trans (Finset.subset_insert _ _), hi, fun w => ?_⟩
      rintro _ ⟨k, ⟨hk, hw⟩, rfl⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine Submodule.span_mono (Set.image_mono fun l hl => ?_) hv
        exact ⟨hl, (hmax l (hS hl)).trans hw⟩
      · exact hspan w ⟨k, ⟨hk, hw⟩, rfl⟩
    · refine ⟨insert a S, Finset.insert_subset_insert _ hS, ?_, fun w => ?_⟩
      · rw [Finset.coe_insert]
        exact hi.insert hv
      rintro _ ⟨k, ⟨hk, hw⟩, rfl⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Submodule.subset_span ⟨k, ⟨Finset.mem_insert_self _ _, hw⟩, rfl⟩
      · refine Submodule.span_mono (Set.image_mono fun l hl => ?_) (hspan w ⟨k, ⟨hk, hw⟩, rfl⟩)
        exact ⟨Finset.mem_insert_of_mem hl.1, hl.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position
end
