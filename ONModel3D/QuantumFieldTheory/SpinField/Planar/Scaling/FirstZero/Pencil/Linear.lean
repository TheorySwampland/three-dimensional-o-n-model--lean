module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Response
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Only one positive test is marked. Its real linearity passes through
the absolutely convergent row and then through every horizontal jet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision
open List (replicate)

variable {μ : FieldLaw 2} {A : Source} {f g : RealTest}

private theorem word_one (μ : FieldLaw 2) (A : Source) (f : RealTest) (j : ℕ) :
    word μ A f j 1 = moment μ (f :: replicate j (A 0)) (replicate (j+1) (A 1)) := by
  rw [word, List.replicate_succ, moment_perm_left μ List.perm_middle, List.replicate_zero,
    List.append_nil]

theorem coeff_add_one (hm : RegularLaw μ) (A : Source) (f g : RealTest) (j : ℕ) :
    coeff μ A (f+g) j 1 = coeff μ A f j 1 + coeff μ A g j 1 := by
  simp only [coeff, word_one, moment_add_left hm.products, add_div]

theorem coeff_smul_one (μ : FieldLaw 2) (A : Source) (f : RealTest) (c : ℝ) (j : ℕ) :
    coeff μ A (c • f) j 1 = (c : ℂ) * coeff μ A f j 1 := by
  simp only [coeff, word_one, moment_smul_left, mul_div_assoc]

variable (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
include hm ha hf

theorem response_entire : Differentiable ℂ (response μ A f) := by
  obtain ⟨_,hC,h⟩ := bound_self hm ha hf
  exact h.row_entire hC 1

theorem response_hasSum (w : ℂ) :
    HasSum (fun j => coeff μ A f j 1 * w^j) (response μ A f w) := by
  obtain ⟨_,hC,h⟩ := bound_self hm ha hf
  exact h.row_hasSum hC 1 w

theorem response_add (hg : Window g) :
    response μ A (f+g) = response μ A f + response μ A g := by
  funext w
  rw [Pi.add_apply, ← ((response_hasSum hm ha hf w).add (response_hasSum hm ha hg w)).tsum_eq]
  exact tsum_congr fun j => by rw [coeff_add_one hm, add_mul]

theorem response_smul {c : ℝ} (hc : 0 ≤ c) :
    response μ A (c • f) = fun w => (c : ℂ) * response μ A f w := by
  have hcf : Window (c • f) :=
    ⟨hf.1.smul_left (f := fun _ => c), fun x => mul_nonneg hc (hf.2 x)⟩
  funext w
  refine (response_hasSum hm ha hcf w).unique
    (((response_hasSum hm ha hf w).mul_left (c : ℂ)).congr_fun fun j => ?_)
  rw [coeff_smul_one, mul_assoc]

theorem slope_add (hg : Window g) (m : ℕ) (z : ℂ) :
    slope μ A m z (f+g) = slope μ A m z f + slope μ A m z g := by
  simp only [slope, response_add hm ha hf hg, Pi.add_apply, mul_add]
  exact iteratedDeriv_fun_add
    (differentiable_id.mul (response_entire hm ha hf)).contDiff.contDiffAt
    (differentiable_id.mul (response_entire hm ha hg)).contDiff.contDiffAt

theorem slope_smul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (z : ℂ) :
    slope μ A m z (c • f) = (c : ℂ) * slope μ A m z f := by
  rw [slope, response_smul hm ha hf hc,
    show (fun w => w * ((c : ℂ) * response μ A f w)) =
      (fun w => (c : ℂ) * (w * response μ A f w)) from funext fun _ => mul_left_comm _ _ _,
    iteratedDeriv_const_mul_field, slope]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
