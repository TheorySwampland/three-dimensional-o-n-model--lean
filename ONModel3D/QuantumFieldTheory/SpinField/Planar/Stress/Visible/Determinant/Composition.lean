module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant.Definition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-!
# The continuous composition identity for signed minors

Expand one determinant against a product of independent columns.
Expanding the other determinant then permutes those same columns.
The two permutation signs cancel, leaving exactly k! equal terms.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant

open MeasureTheory
open scoped BigOperators

open Matrix

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {k : ℕ}
    {F G : Fin k → X → ℝ} {p : X → ℝ}

def sample (F : Fin k → X → ℝ) (x : Fin k → X) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => F i (x j)

def kernel (ν : Measure X) (p : X → ℝ) (F G : Fin k → X → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ x, F i x * G j x * p x ∂ν

abbrev copies (ν : Measure X) (k : ℕ) := Measure.pi fun _ : Fin k => ν

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem continuous_sample (hF : ∀ i, Continuous (F i)) : Continuous (sample F) :=
  continuous_matrix fun i j => (hF i).comp (continuous_apply j)

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [TopologicalSpace X] in
theorem prod_eq (p : X → ℝ) :
    (∫ x, ∏ j, p (x j) ∂copies ν k) = (∫ y, p y ∂ν)^k := by
  rw [show (∫ y, p y ∂ν)^k = ∏ _j : Fin k, (∫ y, p y ∂ν) from (Fin.prod_const k _).symm]
  exact integral_fin_nat_prod_eq_prod (E := fun _ : Fin k => X) (μ := fun _ => ν) (fun _ => p)

private theorem column (ν : Measure X) [IsFiniteMeasure ν]
    (hp : Continuous p) (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (τ : Equiv.Perm (Fin k)) :
    (∫ x, (sample F x).det * (∏ j, G (τ j) (x j)) * (∏ j, p (x j)) ∂copies ν k) =
      ((kernel ν p F G).submatrix id τ).det := by
  let Z (σ : Equiv.Perm (Fin k)) (x : Fin k → X) :=
    ((σ.sign : ℤ) : ℝ) * ∏ j, F (σ j) (x j) * G (τ j) (x j) * p (x j)
  have hz (σ : Equiv.Perm (Fin k)) : Continuous (Z σ) :=
    continuous_const.mul (continuous_finsetProd _ fun j _ =>
      (((hF _).mul (hG _)).mul hp).comp (continuous_apply j))
  have h (x : Fin k → X) : (sample F x).det * (∏ j, G (τ j) (x j)) * (∏ j, p (x j)) =
      ∑ σ, Z σ x := by
    simp only [Matrix.det_apply', sample, of_apply, Finset.sum_mul, Z,
      Finset.prod_mul_distrib, mul_assoc]
  simp only [h]
  rw [integral_finsetSum _ (fun σ _ =>
    (hz σ).integrable_of_hasCompactSupport (.of_compactSpace _)), Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [Z]
  rw [integral_const_mul]
  exact congrArg (((σ.sign : ℤ) : ℝ) * ·)
    (integral_fin_nat_prod_eq_prod (E := fun _ : Fin k => X) (μ := fun _ => ν)
      (fun i x => F (σ i) x * G (τ i) x * p x))

/-- The integral form of the signed-minor composition formula. -/
theorem composition (hp : Continuous p) (hF : ∀ i, Continuous (F i))
    (hG : ∀ i, Continuous (G i)) :
    (∫ x, (sample F x).det * (sample G x).det * (∏ j, p (x j)) ∂copies ν k) =
      k.factorial * (kernel ν p F G).det := by
  let Z (τ : Equiv.Perm (Fin k)) (x : Fin k → X) :=
    ((τ.sign : ℤ) : ℝ) *
      ((sample F x).det * (∏ j, G (τ j) (x j)) * (∏ j, p (x j)))
  have hz (τ : Equiv.Perm (Fin k)) : Continuous (Z τ) :=
    continuous_const.mul (((continuous_sample hF).matrix_det.mul
      (continuous_finsetProd _ fun j _ => (hG _).comp (continuous_apply j))).mul
        (continuous_finsetProd _ fun j _ => hp.comp (continuous_apply j)))
  have he (x : Fin k → X) :
      (sample F x).det * (sample G x).det * (∏ j, p (x j)) = ∑ τ, Z τ x := by
    rw [Matrix.det_apply' (sample G x), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [Z, sample, of_apply]
    ac_rfl
  simp only [he]
  rw [integral_finsetSum _ (fun τ _ =>
    (hz τ).integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hd (τ : Equiv.Perm (Fin k)) : (∫ x, Z τ x ∂copies ν k) = (kernel ν p F G).det := by
    dsimp only [Z]
    rw [integral_const_mul, column ν hp hF hG, Matrix.det_permute',
      ← mul_assoc, ← Int.cast_mul]
    have hs : (τ.sign : ℤ) * (τ.sign : ℤ) = 1 :=
      congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self τ.sign)
    rw [hs, Int.cast_one, one_mul]
  simp only [hd, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

theorem kernel_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : Continuous p) (hp' : ∀ x, 0 ≤ p x) (hC : (∫ x, p x ∂ν) ≤ C)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hf : ∀ x, |(sample F x).det| ≤ A) (hg : ∀ x, |(sample G x).det| ≤ B) :
    |(kernel ν p F G).det| ≤ A * B * C^k / k.factorial := by
  rw [le_div_iff₀ (by positivity), mul_comm _ ((k.factorial : ℕ) : ℝ)]
  have hdet := congrArg abs (composition (ν := ν) hp hF hG)
  rw [abs_mul (k.factorial : ℝ), abs_of_nonneg (Nat.cast_nonneg k.factorial : 0 ≤ (k.factorial : ℝ))] at hdet
  rw [← hdet]
  let m := fun x : Fin k → X => ∏ i, p (x i)
  have hc : Continuous m := continuous_finsetProd _ fun i _ => hp.comp (continuous_apply i)
  have hm : Integrable m (copies ν k) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm' (x) : 0 ≤ m x := Finset.prod_nonneg fun _ _ => hp' _
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hm.const_mul (A * B)) ?_).trans ?_)
  · filter_upwards with x
    change |(sample F x).det * (sample G x).det * m x| ≤ A * B * m x
    rw [abs_mul, abs_mul, abs_of_nonneg (hm' x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf x) (hg x) (abs_nonneg _) hA) (hm' x)
  · rw [integral_const_mul]
    unfold m
    rw [prod_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg hp') hC _) (mul_nonneg hA hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant
end
