module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Drift

/-!
# Signs of the functional on spin words

A word with an even number of spins of one component does not see the source,
because the source changes sign with that component. The first ordered
product of two spins is folded, so its value is nonnegative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (M Positive)
open Scaling.Collision (cell)
open Lattice.Bound (Base)
open Functional (Word mirror Magnetic Separated color firstFold)
open Overlap
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Both internal reflections change the sign of the source. -/
theorem parity (hν : IsFreeBoundaryState betaChi ν) {w : Word} {j : Fin 2} (hw : Magnetic w)
    (hj : Even (color j w)) : functional ν z a b r h w = 0 := by
  obtain ⟨n, l, y, rfl⟩ := Functional.exists_word hw
  have hsign : (∏ i, colorSign j ((.inl ∘ l : Fin n → Base) i)) = 1 := by
    change (∏ i, if l i = j then (-1 : ℝ) else 1) = 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [Functional.color_word] at hj
    exact hj.neg_one_pow
  have hr : ratio ν a b r h (fun k => reading z (r k) (Functional.word (.inl ∘ l) y)) =
      fun _ => 0 := by
    funext k
    refine ratio_fixed (X := reading z (r k) (Functional.word (.inl ∘ l) y)) hν j
      (fun σ => ?_) k
    rw [reading_letters, letters_turn, hsign, one_mul]
  unfold functional value
  rw [hr]
  exact tendsto_const_nhds.limUnder_eq

/-- The first ordered product of two spins in front of the mirror. -/
theorem positive (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hm : Moves ν z a b r h) {u v : Point 2} (hu : 0 < u 0) (hv : 0 < v 0) (huv : u ≠ v) :
    0 ≤ firstFold (functional ν z a b r h) u v 0 := by
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  let p : Config 2 0 := Fin.elim0
  have hi (e : Fin 2 × Fin 2) : Function.Injective (corner mirror u v e) := by
    have h₁ := corner_injective (p := p) hu hv (fun k => k.elim0) huv
      (Function.injective_of_subsingleton _) (fun k => k.elim0) (fun k => k.elim0) e
    exact (Fin.append_injective_iff.mp h₁).1
  let c (e : Fin 2 × Fin 2) : ℝ := if e.2 = 0 then 1 else -1
  let s (e : Fin 2 × Fin 2) (j : ℕ) := corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e
  have ht := tendsto_finsetSum Finset.univ fun e _ =>
    (hm ![.inl 0, .inl 1] (corner mirror u v e) (hi e) (s e)
      ((corner_tendsto hr u v e).mono_left hyper_atTop)).const_mul (c e)
  have hsum : ∑ e, c e * functional ν z a b r h
      (Functional.word ![.inl 0, .inl 1] (corner mirror u v e)) =
      firstFold (functional ν z a b r h) u v 0 := by
    rw [← first_sum]
    simp only [add_zero, c]
  rw [hsum] at ht
  refine ge_of_tendsto' ht fun j => ?_
  have hh := ratio_sum ν a b r h Finset.univ c
    (Z := fun e j => head z (r j) ![.inl 0, .inl 1] (s e j)) (j := j)
    fun e _ => head_bounded z (r j) _ _
  refine le_of_le_of_eq ?_ hh
  refine ratio_nonneg hν ?_
  change Positive (∑ e : Fin 2 × Fin 2, (if e.2 = 0 then (1 : ℝ) else -1) •
    head z (r j) ![.inl 0, .inl 1] (corner M (cell (mesh (r j)) u) (cell (mesh (r j)) v) e))
  rw [first_heads]
  exact .smul (sq_nonneg _) ((Positive.plus 0 _).mul (.minus 1 _ (cell_front (r j) hv)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Field
end
