module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Trim
import UniqueCFT.Analysis.HarmonicProfile

/-! Short tuples in the larger table have unique lifts to the
retained table. The only difference on these tuples is the change in
the posterior mixed derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {T : Grid.Table I} {U : Grid.Table J} {e : J ↪ I} {L M : ℝ}

namespace Trim

theorem sum_included (h : Trim T U e L) (n : ℕ) (f : (Fin n → I) → ℝ) :
    (∑ i, if Grid.Included T L n i then f i else 0) =
      ∑ j, if Grid.Included U L n j then f (e ∘ j) else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => e ∘ j) ?_ ?_ ?_ fun _ _ => rfl
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.included n j).mpr
      (Finset.mem_filter.mp hj).2⟩
  · intro j _ j' _ he
    exact funext fun k => e.injective (congrFun he k)
  · intro i hi
    have hI := (Finset.mem_filter.mp hi).2
    obtain ⟨j,rfl⟩ := h.lift i hI
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.included n j).mp hI⟩,rfl⟩

omit [Fintype I] in
theorem weight_le {n : ℕ} {i : Fin n → I} (p : Part) (hT : T.pos T.root = 0)
    (hM : 1 ≤ M) (hi : Grid.Included T M n i) (b : Fin n → Posterior.Axis) :
    |Chain.weight n (polarization p) (T.pos ∘ i) b| ≤ 4096 * M ^ 3 := by
  obtain ⟨⟨hn,hr⟩,_,hd⟩ := hi
  refine Chain.weight_bound n p hM (fun k => ?_) b
  have hx := hd k ⟨0,hn⟩
  rw [hr,hT,sub_zero] at hx
  exact (UniqueCFT.norm_le_euclidean_radius _).trans hx

/-- The diameter test and factorial remain those of the retained table. -/
def shortCost (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (y : I × Fin 2 → ℝ) (z : J × Fin 2 → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i, if Grid.Included U L n i then
    ∑ b, |Posterior.mixed ν T.signal T.velocity y n (e ∘ i) b -
      Posterior.mixed ν U.signal U.velocity z n i b|
  else 0

theorem short_le (h : Trim T U e L) (ν : Grid.Law) (p : Part)
    (hT : T.pos T.root = 0) (hL : 1 ≤ L) (y : I × Fin 2 → ℝ) (z : J × Fin 2 → ℝ) (n : ℕ) :
    |Grid.chain ν L p T y n - Grid.chain ν L p U z n| ≤
      4096 * L ^ 3 * shortCost T U e ν y z L n := by
  rw [Grid.chain, Grid.chain, h.sum_included n,← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹),shortCost,
    mul_left_comm (4096 * L ^ 3),Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : Grid.Included U L n i
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun b _ => ?_
    have he : T.pos ∘ (e ∘ i) = U.pos ∘ i := funext fun k => (h.pos (i k)).symm
    rw [he, ← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_le p (h.center hT) hL hi b) (abs_nonneg _)
  · simp only [ite_eq_right hi,sub_zero,abs_zero,mul_zero,le_refl]

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
