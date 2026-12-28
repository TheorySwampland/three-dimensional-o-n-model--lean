module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Cost
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell

/-! For two individual spin units there is room for two inverse
powers of the pair separation. The proof uses only shell counting
and the identity between the spin and sampling units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory
open Contact (size size_nonneg)
open OrderedPhase.Longitudinal (contactWeight_sq_box)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem count (a : Spacing) :
    ∑ d ∈ box (meshRadius a), (meshRadius a * contactWeight d) ^ 2 ≤
      52 * (meshRadius a : ℝ) ^ 3 := by
  let R := meshRadius a
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast meshRadius_pos a
  simp only [mul_pow, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (contactWeight_sq_box R) (sq_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (show 26 * ((R : ℝ) + 1) ≤ 52 * R by linarith)
    (sq_nonneg _)).trans_eq (by unfold R; ring)

private theorem row (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (p : RealTest) (z : Site) :
    |sampleCoeff ν a p z| * unit ν a ≤
      amplitude ν (meshRadius a) * unit ν a * SchwartzMap.seminorm ℝ 0 0 p := by
  have hp := (amplitude_pos (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)).le
  rw [sampleCoeff, abs_mul, abs_of_nonneg hp, mul_right_comm]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
    (SchwartzMap.norm_le_seminorm ℝ p _)) (mul_nonneg hp (unit_pos hν a).le)

theorem inner_sq (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (p : RealTest)
    (X : Finset (Fin 2 → Site)) (hX : ∀ x ∈ X, x 1 - x 0 ∈ box (meshRadius a)) :
    ∑ x ∈ X, |weight ν a (fun _ => p) x| * unit ν a ^ 2 *
      (meshRadius a * contactWeight (x 1 - x 0)) ^ 2 ≤
        size p * (52 * SchwartzMap.seminorm ℝ 0 0 p) := by
  let R := meshRadius a
  let A := amplitude ν R
  let S := SchwartzMap.seminorm ℝ 0 0 p
  have hS : 0 ≤ S := apply_nonneg _ _
  have hA : 0 < A := amplitude_pos (Threshold.twoPoint_nonneg hν) (meshRadius_pos a)
  let f (x : Site) := |sampleCoeff ν a p x| * unit ν a
  let g (d : Site) := (A * unit ν a * S) * (R * contactWeight d) ^ 2
  let T := X.image (fun x => x 0)
  have hu := unit_pos hν a
  have hf (x) : 0 ≤ f x := mul_nonneg (abs_nonneg _) hu.le
  have hg (d) : 0 ≤ g d := by unfold g; positivity
  have hc : ∑ d ∈ box R, g d ≤ 52 * S := by
    unfold g
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (count a) (by positivity :
      0 ≤ A * unit ν a * S)).trans_eq ?_
    calc
      _ = 52 * S * (A * unit ν a * (R : ℝ) ^ 3) := by unfold R; ring
      _ = _ := by rw [cancel_unit hν, mul_one]
  have he (x : Fin 2 → Site) :
      |weight ν a (fun _ => p) x| * unit ν a ^ 2 * (R * contactWeight (x 1 - x 0)) ^ 2 ≤
        f (x 0) * g (x 1 - x 0) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (row hν a p (x 1)) (sq_nonneg _)) (hf (x 0)))
    rw [weight, Fin.prod_univ_two, abs_mul]
    unfold f
    ring
  refine (Finset.sum_le_sum fun x _ => he x).trans ?_
  refine le_trans ?_ (mul_le_mul (sample_unit hν a p T) hc
    (Finset.sum_nonneg fun d _ => hg d) (size_nonneg p))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn pairDisplacement.symm pairDisplacement.symm.injective.injOn
    ?_ (fun _ _ => le_rfl) (fun z _ _ => mul_nonneg (hf z.1) (hg z.2))
  rintro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hX x hx⟩

theorem unit_square (hν : IsFreeBoundaryState betaChi ν) (p : RealTest) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Spacing) (X : Finset (Fin 2 → Site)),
      (∀ x ∈ X, 1 ≤ dist (x 1) (x 0)) →
      ∑ x ∈ X, |weight ν a (fun _ => p) x| * unit ν a ^ 2 * cost a x ^ 2 ≤ D := by
  have hs := size_nonneg p
  have hp := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) p
  refine ⟨50 * size p ^ 2 + 32 * (size p * (52 * SchwartzMap.seminorm ℝ 0 0 p)),
    by positivity, fun a X hX => ?_⟩
  let f := fun x : Fin 2 → Site => |weight ν a (fun _ => p) x| * unit ν a ^ 2
  have hf (x) : 0 ≤ f x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hu : ∑ x ∈ X, f x ≤ size p ^ 2 := by
    simpa only [Fin.prod_const] using unit_mass hν a (fun _ : Fin 2 => p) X
  let Z := fun x : Fin 2 → Site => x 1 - x 0 ∈ box (meshRadius a)
  let c := fun x : Fin 2 → Site => (meshRadius a : ℝ) * contactWeight (x 1 - x 0)
  have hi := inner_sq hν a p (X.filter Z) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have he (x) (hx : x ∈ X) : cost a x ^ 2 ≤ 50 + 32 * (if Z x then c x ^ 2 else 0) := by
    have ht := (pow_le_pow_left₀ (cost_nonneg a x) (cost_le a x (hX x hx)) 2).trans add_sq_le
    refine ht.trans_eq ?_
    unfold Z c
    split <;> ring
  refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (he x hx) (hf x)).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 50))
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 32)))
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [f, Z, c]
  split <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
