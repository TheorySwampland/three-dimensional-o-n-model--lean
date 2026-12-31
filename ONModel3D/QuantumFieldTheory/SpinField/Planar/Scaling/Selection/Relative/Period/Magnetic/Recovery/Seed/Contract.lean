module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vector

/-! A quotient identity of insertion columns specializes to every velocity in the lower jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [Fintype ι] [DecidableEq ι] [CompleteSpace X] [Fintype I] [Fintype J]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {x : I → (ι → ℝ) → X} {L : (ι → ℝ) → X →L[ℝ] ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem transport {p : I → Separated.Quotient F M} {z : J → Separated.Quotient F M}
    {W : Matrix I I (Separated.Quotient F M)} {H : Matrix J I (Separated.Quotient F M)}
    (h : ∀ y, p ⬝ᵥ (W *ᵥ y) = z ⬝ᵥ (H *ᵥ y)) (u : I → Jet ℂ n) :
    (fun i => Separated.along hn ψ (p i)) ⬝ᵥ ((Separated.along hn ψ).mapMatrix W *ᵥ u) =
    (fun j => Separated.along hn ψ (z j)) ⬝ᵥ (H.map (Separated.along hn ψ) *ᵥ u) := by
  have he (k : I) : ∑ i, p i * W i k = ∑ j, z j * H j k := by
    have h₁ {L : Type} (Z : Matrix L I (Separated.Quotient F M)) :
        Z *ᵥ Pi.single k 1 = fun i => Z i k := by
      funext i
      rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem k (mem_univ _)]
      · rw [Pi.single_eq_same]
        exact mul_one (Z i k)
      intro j _ hne
      rw [Pi.single_eq_of_ne hne]
      exact mul_zero (Z i j)
    have hg := h (Pi.single k 1)
    rw [h₁,h₁] at hg
    exact hg
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,mul_sum,
    ← mul_assoc]
  rw [sum_comm,sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun k _ => ?_
  have hi := congrArg (Separated.along hn ψ) (he k)
  simp only [map_sum,map_mul] at hi
  rw [← sum_mul,← sum_mul,hi]

def column (W : Matrix I I (Separated.Quotient F M)) (x : I → (ι → ℝ) → X)
    (u : I → Jet ℂ n) : Values n X :=
  vector ((Separated.along hn ψ).mapMatrix W *ᵥ u) (fun i => expand hn ψ (x i))

theorem read_column (hx : ∀ i, AnalyticAt ℝ (x i) 0) (hL : AnalyticAt ℝ L 0)
    {z : J → Separated.Quotient F M}
    {W : Matrix I I (Separated.Quotient F M)} {H : Matrix J I (Separated.Quotient F M)}
    (h : ∀ y, (fun i => sample F M (fun t => L t (x i t))) ⬝ᵥ (W *ᵥ y) = z ⬝ᵥ (H *ᵥ y))
    (u : I → Jet ℂ n) :
    pair (expand hn ψ L) (column hn ψ W x u) =
      (fun j => Separated.along hn ψ (z j)) ⬝ᵥ (H.map (Separated.along hn ψ) *ᵥ u) := by
  rw [column,expand_vector hn ψ hx hL]
  exact transport hn ψ h u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
