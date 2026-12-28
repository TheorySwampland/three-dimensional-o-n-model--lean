module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

/-! Finite normalization factors for the two tables. Their bounds
are independent of all insertion channels and shells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing)
open Tail (nodes points scale pairWeight mem_points)
open Contact (width width_bounds)
open Observation.Lattice (term value)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ξ σ δ B : ℝ}

theorem word_mass (hν : IsFreeBoundaryState betaChi ν) (i : Separate.Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Spacing) (l : Fin i.n → Fin 2),
      ∑ x ∈ points ν a i, |weight ν a i.f x| * spinMoment ν l x ≤ C := by
  obtain ⟨C, hC, hc⟩ := mass_bound hν i.f
  refine ⟨C, hC, fun a l => ?_⟩
  refine le_trans ?_ (((summable_term l i.f ν a).abs.sum_le_tsum (points ν a i)
    (fun _ _ => abs_nonneg _)).trans (hc a l))
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [term, abs_mul, abs_of_nonneg ((Mesh.input_of_free hν).positive i.n l x)]
  rfl

theorem coefficient (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      let a := spacing t
      let s := scale ξ σ t
      let m := width ξ σ t
      let M := ∑ x ∈ points ν a i, weight ν a i.f x * spinMoment ν i.l x
      let N := ∑ x ∈ nodes ν a s p m, pairWeight ν a s p m x * spinMoment ν (fun _ => 0) x
      0 < N ∧ |i.n * M / (2 * N)| ≤ K := by
  obtain ⟨L, K, _, hL, hK, _, hc⟩ := Tail.comparison hν hS hp i hξ hξ₁ hσ hδ hB
    (Eventually.of_forall fun _ => hr _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, width_bounds hξ hξ₁ hσ] with t ht hw
  have he : (∑ x ∈ points ν (spacing t) i, weight ν (spacing t) i.f x * spinMoment ν i.l x) =
      value ν (spacing t) i.l i.f :=
    (tsum_eq_sum fun _ hx => by rw [not_not.mp (mt mem_points.mpr hx), zero_mul]).symm
  dsimp only
  rw [he]
  dsimp only [Tail.probe] at ht
  rw [Tail.away_sum hw.1] at ht
  simpa only [pairWeight, mul_assoc] using And.intro (hL.trans_le ht.1) ht.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
