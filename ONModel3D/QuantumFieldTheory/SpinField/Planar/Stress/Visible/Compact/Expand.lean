module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Split

/-!
# Exact expansion in the presence of a bounded local source

The expansion is pointwise before integration. The local reading and
all unexpanded physical templates can be retained as a single bounded
factor, regardless of their supports.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {k m : ℕ} {Δ B : ℝ} {ξ : Fin k → Tensor} {δ : Fin k → ℝ}
    {X : Config 2 k} {Y : Config 2 m}

theorem physical_spinWord (z : Spacing → Spacing) (Δ B : ℝ) (b : Spacing)
    (r : ℕ+) (A : Tensor) (l : Fin m → Fin 2) (x : Site) (y : Fin m → Site)
    (σ : SpinConfiguration 2) :
    physical Δ B z b r A (QFTInfra.LatticeMaximalCorrelation.translate x σ) *
        spinWord z b l y σ =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread b r).val) A i *
        spinWord z b (labels l i) (sites r (x, y) i) σ := by
  simp only [physical, stress, spinWord, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, star_trivial, Fintype.sum_prod_type, Insertion.Radial.coefficient,
    Insertion.Radial.amplitude, color, sites, labels, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, spread, Finset.mul_sum, Finset.sum_mul, QFTInfra.LatticeMaximalCorrelation.translate,
    zero_add, sub_eq_add_neg]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem physical_pairing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ B : ℝ) (b : Spacing)
    (r : ℕ+) (A : Tensor) (l : Fin m → Fin 2) (x : Site) (y : Fin m → Site)
    {F : Observable} (hF : IsBoundedObservable F) :
    pairing ν (fun σ => F σ *
      physical Δ B z b r A (QFTInfra.LatticeMaximalCorrelation.translate x σ))
      (spinWord z b l y) =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread b r).val) A i *
        pairing ν F (spinWord z b (labels l i) (sites r (x, y) i)) := by
  have hf (i : Index) := (hF.mul (spinWord_bounded z b (labels l i) (sites r (x, y) i))).integrable ν
  simp only [pairing, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [mul_assoc, physical_spinWord, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem read_pairing_succ (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Z : Local c n) (z : Spacing → Spacing) (Δ B : ℝ)
    (ξ : Fin (k+1) → Tensor) (x : Fin (k+1) → Site) (δ : Fin (k+1) → ℝ)
    (j : ℕ) (l : Fin m → Fin 2) (y : Fin m → Site) :
    let b := mesh (n j)
    let r := Shell.Visitor.width (δ 0) b
    pairing ν (read Z z Δ B ξ x δ j) (spinWord z b l y) =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread b r).val) (ξ 0) i *
        pairing ν (read Z z Δ B (Fin.tail ξ) (Fin.tail x) (Fin.tail δ) j)
          (spinWord z b (labels l i) (sites r (x 0, y) i)) := by
  rw [show read Z z Δ B ξ x δ j = _ from funext (read_succ Z z Δ B ξ x δ j)]
  exact physical_pairing ν z Δ B _ _ _ _ _ _ (read_bounded ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
