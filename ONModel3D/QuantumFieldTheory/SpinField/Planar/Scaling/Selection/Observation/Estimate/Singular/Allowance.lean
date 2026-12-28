module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Square

/-! The prediction may use either a spin correlation or a product of
individual magnetic units. Both terms in the absolute allowance are
summed independently, with no pointwise comparison between them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Tail (points nodes pairWeight mem_nodes)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {B δ : ℝ}

def word (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : Weight n :=
  fun a u x => spinMoment ν u x + unit ν a ^ n

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) : Weight 2 :=
  fun a v x => spinMoment ν v x * profile a k x + unit ν a ^ 2 * growth a k x * cost a x ^ 2

theorem word_summed (hν : IsFreeBoundaryState betaChi ν) (i : Separate.Test) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ a l, Summed (points ν a i) (weight ν a i.f) (word ν i.n a l) F := by
  obtain ⟨C, hC, hc⟩ := word_mass hν i
  refine ⟨C + ∏ j, Contact.size (i.f j), add_nonneg hC
    (Finset.prod_nonneg fun _ _ => Contact.size_nonneg _), fun a l => ⟨?_, ?_⟩⟩
  · exact fun x _ => add_nonneg ((Mesh.input_of_free hν).positive i.n l x)
      (pow_nonneg (unit_pos hν a).le _)
  simp only [word, mul_add, Finset.sum_add_distrib]
  exact add_le_add (hc a l) (unit_mass hν a i.f _)

theorem weighted_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (m : ℕ) (x : Fin 2 → Site) {k : ℕ} {p q : RealTest}
    (hq : ∀ y : Point 2, |p y| * (1 + ‖y‖) ^ k ≤ |q y|) :
    |pairWeight ν a s p m x| * growth a k x ≤ |weight ν a (fun _ => q) x| := by
  rw [pairWeight, abs_mul, abs_of_nonneg (Contact.retained_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (Contact.retained_le _ _)) (growth_nonneg _ _ _)).trans ?_
  simp only [weight, Finset.abs_prod]
  rw [growth, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [sampleCoeff, sampleCoeff, abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have he := Tail.dominated s p (latticePoint a.val (x j))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (hq _)

theorem pair_summed (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) (p : RealTest) (k : ℕ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ a s m, 0 < m → ∀ v,
      Summed (nodes ν a s p m) (pairWeight ν a s p m) (pair ν k a v) Y := by
  obtain ⟨C, hC, hc⟩ := weighted_mass hν hδ hB hr p k
  obtain ⟨q, hq⟩ := polynomial p k
  obtain ⟨D, hD, hd⟩ := unit_square hν q
  refine ⟨C + D, add_nonneg hC hD, fun a s m hm v => ⟨?_, ?_⟩⟩
  · exact fun x _ => add_nonneg
      (mul_nonneg ((Mesh.input_of_free hν).positive 2 v x) (profile_nonneg a k x))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (growth_nonneg a k x)) (sq_nonneg _))
  simp only [pair, mul_add, Finset.sum_add_distrib]
  refine add_le_add (hc a s m hm v) ?_
  refine le_trans ?_ (hd a (nodes ν a s p m) fun _ hx =>
    (show (1 : ℝ) ≤ m by exact_mod_cast hm).trans (mem_nodes.mp hx).2.le)
  refine Finset.sum_le_sum fun x _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (weighted_pair ν a s m x hq) (sq_nonneg _)) (sq_nonneg _))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
