module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Cost

/-! Polynomial growth in both physical centers can be paid by one
fixed Schwartz probe, independently of the mesh and truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.Stiffness.Joint (coord coord_apply)
open Tail (nodes pairWeight mem_nodes)
open Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B δ : ℝ}

theorem polynomial (p : RealTest) (k : ℕ) :
    ∃ q : RealTest, ∀ y : Point 2, |p y| * (1 + ‖y‖) ^ k ≤ |q y| := by
  induction k with
  | zero => exact ⟨p, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(2 : ℝ) • q + ∑ j, coord j (coord j q), fun y => ?_⟩
    let A := ∑ j, y j ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy : ‖y‖ ≤ 1 + A := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have hj : y j ^ 2 ≤ A := Finset.single_le_sum (f := fun i => y i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (y j - 1), sq_nonneg (y j + 1)]
    have he : ((2 : ℝ) • q + ∑ j, coord j (coord j q)) y = q y * (2 + A) := by
      simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, coord_apply, A, mul_add,
        Finset.mul_sum]
      rw [mul_comm (q y) 2]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 + A), pow_succ, ← mul_assoc]
    exact mul_le_mul (hq y) (by linarith) (by positivity) (abs_nonneg _)

def growth (a : Spacing) (k : ℕ) (x : Fin 2 → Site) : ℝ :=
  ∏ j, (1 + ‖jointPoint a x j‖) ^ k

def profile (a : Spacing) (k : ℕ) (x : Fin 2 → Site) : ℝ :=
  growth a k x * cost a x

theorem growth_nonneg (a : Spacing) (k : ℕ) (x : Fin 2 → Site) : 0 ≤ growth a k x :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem profile_nonneg (a : Spacing) (k : ℕ) (x : Fin 2 → Site) : 0 ≤ profile a k x :=
  mul_nonneg (growth_nonneg _ _ _) (cost_nonneg _ _)

theorem growth_term (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (l : Fin 2 → Fin 2) (x : Fin 2 → Site) {k : ℕ} {p q : RealTest}
    (hq : ∀ y : Point 2, |p y| * (1 + ‖y‖) ^ k ≤ |q y|) :
    |term ν a l (fun _ => p) x| * growth a k x ≤ |term ν a l (fun _ => q) x| := by
  simp only [term, abs_mul, Finset.abs_prod]
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [growth, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  rw [sampleCoeff, sampleCoeff, abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)

theorem weighted_mass (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) (p : RealTest) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a s : Spacing) (m : ℕ), 0 < m → ∀ l : Fin 2 → Fin 2,
      ∑ x ∈ nodes ν a s p m, |pairWeight ν a s p m x| *
        (spinMoment ν l x * profile a k x) ≤ C := by
  obtain ⟨q, hq⟩ := polynomial p k
  obtain ⟨C, hC, hc⟩ := uniform hν hδ hB hr q
  refine ⟨C, hC, fun a s m hm l => ?_⟩
  refine le_trans ?_ (hc a l (nodes ν a s p m) fun _ hx =>
    (show (1 : ℝ) ≤ m by exact_mod_cast hm).trans (mem_nodes.mp hx).2.le)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [profile, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pair_le_term hν p a s m l x) (growth_nonneg _ _ _)).trans
      (growth_term ν a l x hq)) (cost_nonneg a x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
