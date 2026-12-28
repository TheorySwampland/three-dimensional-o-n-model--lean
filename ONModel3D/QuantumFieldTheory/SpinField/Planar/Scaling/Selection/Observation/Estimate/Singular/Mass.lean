module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Moment

/-! A signed probe can pay one inverse separation in the inner box.
The estimate holds for arbitrary finite subcollections of pairs at
any mesh, with either component assigned to each site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory
open Observation.Lattice (term)
open Contact (size size_nonneg sample_sum)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B δ : ℝ}

theorem pair_le (hν : IsFreeBoundaryState betaChi ν) (l : Fin 2 → Fin 2) (x : Fin 2 → Site) :
    spinMoment ν l x ≤ twoPoint ν (x 1 - x 0) := by
  have h := Mesh.input_of_free hν
  rw [Threshold.twoPoint_eq]
  simp only [spinMoment, Fin.prod_univ_two]
  by_cases hl : l 0 = l 1
  · rw [hl]
    exact (h.symmetric.coordinate_pair h.reflected.stationary (l 1) (x 0) (x 1)).trans_le
      (div_le_self (h.positive.twoPoint_nonneg _) (by norm_num))
  · rw [h.symmetric.coordinate_pair_zero hl]
    exact h.positive.twoPoint_nonneg _

theorem inner (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) (p : RealTest) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Spacing) (l : Fin 2 → Fin 2) (X : Finset (Fin 2 → Site)),
      (∀ x ∈ X, x 1 - x 0 ∈ box (meshRadius a)) →
        ∑ x ∈ X, |term ν a l (fun _ => p) x| *
          (meshRadius a * contactWeight (x 1 - x 0)) ≤ D := by
  obtain ⟨C, hC, hc⟩ := moment hν hδ hB hr
  let S := SchwartzMap.seminorm ℝ 0 0 p
  have hS : 0 ≤ S := apply_nonneg _ _
  refine ⟨size p * S * C, mul_nonneg (mul_nonneg (size_nonneg p) hS) hC.le, fun a l X hX => ?_⟩
  let R := meshRadius a
  let A := amplitude ν R
  let f (x : Site) := |p (latticePoint a.val x)|
  let g (d : Site) := (R : ℝ) * contactWeight d * twoPoint ν d
  let T := X.image (fun x => x 0)
  have hf (x) : 0 ≤ f x := abs_nonneg _
  have hg (d) : 0 ≤ g d := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (contactWeight_nonneg _)) (Threshold.twoPoint_nonneg hν _)
  have he (x : Fin 2 → Site) :
      |term ν a l (fun _ => p) x| * (R * contactWeight (x 1 - x 0)) ≤
        A ^ 2 * S * (f (x 0) * g (x 1 - x 0)) := by
    let d := x 1 - x 0
    have h₁ : f (x 1) ≤ S := (Real.norm_eq_abs _).symm.trans_le (SchwartzMap.norm_le_seminorm ℝ p _)
    have hx := mul_le_mul h₁ (pair_le hν l x)
      ((Mesh.input_of_free hν).positive 2 l x) hS
    have hq : 0 ≤ A ^ 2 * f (x 0) * (R * contactWeight d) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hf _)) (mul_nonneg (Nat.cast_nonneg _)
        (contactWeight_nonneg _))
    simp only [term, Fin.prod_univ_two, sampleCoeff, abs_mul,
      abs_of_nonneg ((Mesh.input_of_free hν).positive 2 l x)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hx hq).trans_eq ?_)
    · unfold A R f d
      rw [← sq_abs (amplitude ν (meshRadius a))]
      ring
    · unfold g d
      ring
  have hs : ∑ x ∈ X, f (x 0) * g (x 1 - x 0) ≤ (∑ z ∈ T, f z) * ∑ d ∈ box R, g d := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_injOn pairDisplacement.symm pairDisplacement.symm.injective.injOn
      ?_ (fun _ _ => le_rfl) (fun z _ _ => mul_nonneg (hf z.1) (hg z.2))
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hX x hx⟩
  obtain ⟨hp, hu⟩ := sample_sum p a
  have ht : (∑ z ∈ T, f z) ≤ (R : ℝ) ^ 3 * size p :=
    (hp.sum_le_tsum T (fun z _ => hf z)).trans hu
  have hb := mul_le_mul ht (hc R) (Finset.sum_nonneg fun d _ => hg d)
    ((Finset.sum_nonneg fun z _ => hf z).trans ht)
  have hm : A ^ 2 * ((R : ℝ) ^ 3 * boxSum ν R) = 1 :=
    amplitude_sq_mul (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)
  refine (Finset.sum_le_sum fun x _ => he x).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs.trans hb) (mul_nonneg (sq_nonneg _) hS)).trans_eq ?_
  calc
    _ = A ^ 2 * ((R : ℝ) ^ 3 * boxSum ν R) * (size p * S * C) := by ring
    _ = _ := by rw [hm, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
