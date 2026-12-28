module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Gaussian
public import Mathlib.Data.Matrix.Mul

/-!
# Gaussian tables under finite linear compression
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open StatisticalMechanics.Cylinder.Characteristic (wave decay wave_add decay_add gaussian)
open Matrix

variable {J K : Type} [Fintype J] [Fintype K]

theorem coordinate (L : StrongDual ℝ (Table I)) :
    ∃ w : Table I, ∀ x, L x = w ⬝ᵥ x := by
  classical
  let u (i : I) := L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)
  refine ⟨fun i => u i 1, fun x => ?_⟩
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) L x]
  refine Finset.sum_congr rfl fun i _ => ?_
  change u i (x i) = u i 1 * x i
  simpa only [smul_eq_mul, mul_one,mul_comm] using (u i).map_smul (x i) (1:ℝ)

theorem fourier (w : Table I) :
    (∫ z, wave (w ⬝ᵥ z) ∂law I) = decay (w ⬝ᵥ w) := by
  simpa only [Real.toNNReal_one,one_mul,law,normal,
    StatisticalMechanics.FixedCenter.Four.Noise.gaussian,Pi.zero_apply] using
    gaussian (show (0:ℝ) ≤ 1 by norm_num) w

omit [Fintype I] in
theorem measurable_matrix (A : Matrix I J ℝ) :
    Measurable (fun x => A *ᵥ x) := by
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun x : Table J => ∑ j, A i j * x j)
  exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))).measurable

theorem dot_pull (A : Matrix I J ℝ) (w : Table I) (x : Table J) :
    w ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ w) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

theorem balance (A : Matrix I J ℝ) (B : Matrix I K ℝ) [DecidableEq I]
    (h : A * Aᵀ + B * Bᵀ = 1) (w : Table I) :
    (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) + (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ w := by
  rw [← dot_pull A, ← dot_pull B, mulVec_mulVec, mulVec_mulVec, ← dotProduct_add,
    ← add_mulVec, h, one_mulVec]

def fuse (A : Matrix I J ℝ) (B : Matrix I K ℝ) (p : Table J × Table K) :=
  A *ᵥ p.1 + B *ᵥ p.2

omit [Fintype I] in
theorem measurable_fuse (A : Matrix I J ℝ) (B : Matrix I K ℝ) :
    Measurable (fuse A B) :=
  ((measurable_matrix A).comp measurable_fst).add ((measurable_matrix B).comp measurable_snd)

theorem fuse_preserving (A : Matrix I J ℝ) (B : Matrix I K ℝ) [DecidableEq I]
    (h : A * Aᵀ + B * Bᵀ = 1) :
    MeasurePreserving (fuse A B) ((law J).prod (law K)) (law I) := by
  refine ⟨measurable_fuse A B, Measure.ext_of_charFunDual ?_⟩
  funext L
  obtain ⟨w,hw⟩ := coordinate L
  rw [charFunDual_apply,integral_map (measurable_fuse A B).aemeasurable
    (by fun_prop),charFunDual_apply]
  change (∫ p, wave (L (fuse A B p)) ∂(law J).prod (law K)) =
    ∫ z, wave (L z) ∂law I
  simp only [hw,fuse,dotProduct_add,dot_pull,wave_add]
  rw [integral_prod_mul (fun x => wave ((Aᵀ *ᵥ w) ⬝ᵥ x)) (fun y => wave ((Bᵀ *ᵥ w) ⬝ᵥ y)),
    fourier, fourier, fourier, ← decay_add, balance A B h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
