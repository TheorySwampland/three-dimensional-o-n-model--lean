module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Corner

/-!
# The overlap identities of the limiting functional

Mirror pairs of a word in front of the mirror may be inserted next to the
bond on the mirror and next to both ordered products of two spins, once the
reading without them vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg M Positive)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Scaling.Collision (cell)
open QFTInfra.Field.CorrelationFunction
open Lattice.Bound (Base)
open Functional (Word mirror flip spinAt bondAt Magnetic Separated Front firstFold secondFold)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M' : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K' : Kernel 2} {Δ : ℝ} {a b : ℕ} {η : ℝ}
    {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem hyper_atTop : (hyperfilter ℕ : Filter ℕ) ≤ atTop := fun _ hs => hyper_le hs

theorem cell_front (r : ℕ) {u : Point 2} (hu : 0 < u 0) : 0 ≤ cell (mesh r) u 0 :=
  Int.floor_nonneg.mpr (div_nonneg hu.le (mesh r).property.le)

/-- The four words of the first ordered product. -/
theorem first_heads (z : Spacing → Spacing) (r : ℕ) (x y : Site) :
    ∑ e : Fin 2 × Fin 2, (if e.2 = 0 then (1 : ℝ) else -1) •
      head z r ![.inl 0, .inl 1] (corner M x y e) =
        (z (mesh r)).val ^ 2 • (Fold.plus 0 x * Fold.minus 1 y) := by
  have h (e : Fin 2 × Fin 2) := spin_head z r (corner M x y e)
  simp only [h]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  funext σ
  simp only [corner, Fold.plus, Fold.minus, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ite_true,
    ite_false]
  ring

/-- The four words of the second ordered product. -/
theorem second_heads (z : Spacing → Spacing) (r : ℕ) (x y : Site) :
    ∑ e : Fin 2 × Fin 2, (if e.1 = 0 then (-1 : ℝ) else 1) •
      head z r ![.inl 0, .inl 1] (corner M x y e) =
        (z (mesh r)).val ^ 2 • (Fold.minus 0 x * Fold.plus 1 y) := by
  have h (e : Fin 2 × Fin 2) := spin_head z r (corner M x y e)
  simp only [h]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  funext σ
  simp only [corner, Fold.plus, Fold.minus, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ite_true,
    ite_false]
  ring

theorem first_sum (D : Word → ℝ) (u v : Point 2) (q : Word) :
    ∑ e : Fin 2 × Fin 2, (if e.2 = 0 then (1 : ℝ) else -1) *
      D (Functional.word ![.inl 0, .inl 1] (corner mirror u v e) + q) = firstFold D u v q := by
  simp only [corner_word]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [one_ne_zero, ite_true, ite_false, firstFold]
  ring

theorem second_sum (D : Word → ℝ) (u v : Point 2) (q : Word) :
    ∑ e : Fin 2 × Fin 2, (if e.1 = 0 then (-1 : ℝ) else 1) *
      D (Functional.word ![.inl 0, .inl 1] (corner mirror u v e) + q) = secondFold D u v q := by
  simp only [corner_word]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [one_ne_zero, ite_true, ite_false, secondFold]
  ring

/-- Both ordered products, for any signs which make the lattice words folded. -/
theorem overlap_corner (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hm : Moves ν z a b r h) (c : Fin 2 × Fin 2 → ℝ) {u v : Point 2} {w : Word}
    (hw : Magnetic w) (hf : Front w) (hu : 0 < u 0) (hv : 0 < v 0)
    (hs : Separated (spinAt 0 u + spinAt 1 v + w))
    (hT : ∀ j, Positive (∑ e, c e • head z (r j) ![.inl 0, .inl 1]
      (corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e)))
    (h₀ : ∑ e, c e * functional ν z a b r h
      (Functional.word ![.inl 0, .inl 1] (corner mirror u v e) + 0) = 0) :
    ∑ e, c e * functional ν z a b r h
      (Functional.word ![.inl 0, .inl 1] (corner mirror u v e) + (w + flip w)) = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  obtain ⟨m, i, p, rfl⟩ := Functional.exists_word hw
  have hs' := Functional.separated_add.mp hs
  have hmem (k : Fin m) : ((.inl (i k), p k) : Functional.Letter) ∈
      Functional.word (.inl ∘ i) p := Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hp (k : Fin m) : 0 < p k 0 := hf _ (hmem k)
  have hpi : Function.Injective p := (Functional.word_separated _ _).mp hs'.2.1
  have huv : u ≠ v := (Functional.separated_add.mp hs'.1).2.2 (.inl 0, u)
    (Multiset.mem_singleton_self _) (.inl 1, v) (Multiset.mem_singleton_self _)
  have hup (k : Fin m) : u ≠ p k := hs'.2.2 (.inl 0, u)
    (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))) _ (hmem k)
  have hvp (k : Fin m) : v ≠ p k := hs'.2.2 (.inl 1, v)
    (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))) _ (hmem k)
  have hi := corner_injective hu hv hp huv hpi hup hvp
  simp only [add_zero] at h₀
  exact heads_vanish he hν ht hm c ![.inl 0, .inl 1]
    (s := fun e j => corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e)
    (fun e => (corner_tendsto hr u v e).mono_left hyper_atTop) i hp hi
    (.of_forall hT) h₀ (corner_second hν hS hl ht hr c i hi)

theorem overlap_first (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hm : Moves ν z a b r h) {u v : Point 2} {w : Word} (hw : Magnetic w) (hf : Front w)
    (hu : 0 < u 0) (hv : 0 < v 0) (hs : Separated (spinAt 0 u + spinAt 1 v + w))
    (h₀ : firstFold (functional ν z a b r h) u v 0 = 0) :
    firstFold (functional ν z a b r h) u v (w + flip w) = 0 := by
  rw [← first_sum] at h₀ ⊢
  refine overlap_corner he hν hS hl ht hm _ hw hf hu hv hs (fun j => ?_) h₀
  rw [first_heads]
  exact .smul (sq_nonneg _) ((Positive.plus 0 _).mul (.minus 1 _ (cell_front (r j) hv)))

theorem overlap_second (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ M' W K' Δ) (ht : BoundedTwist)
    (hm : Moves ν z a b r h) {u v : Point 2} {w : Word} (hw : Magnetic w) (hf : Front w)
    (hu : 0 < u 0) (hv : 0 < v 0) (hs : Separated (spinAt 0 u + spinAt 1 v + w))
    (h₀ : secondFold (functional ν z a b r h) u v 0 = 0) :
    secondFold (functional ν z a b r h) u v (w + flip w) = 0 := by
  rw [← second_sum] at h₀ ⊢
  refine overlap_corner he hν hS hl ht hm _ hw hf hu hv hs (fun j => ?_) h₀
  rw [second_heads]
  exact .smul (sq_nonneg _) ((Positive.minus 0 _ (cell_front (r j) hu)).mul (.plus 1 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
