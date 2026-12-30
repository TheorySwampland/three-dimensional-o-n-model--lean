module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Covariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The affine coefficients under an arbitrary orthogonal map. The six labels
transform by one matrix, and the coefficients are multilinear in the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open QFTInfra.Foundation Matrix
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Chain hiding weight

/-- The matrix of an orthogonal map on translations and rotations. -/
def label (Q : Stress.Tensor) (c b : Label) : ℝ :=
  if c.1 = b.1 then (if b.1 = 0 then 1 else Q.det) * Q c.2 b.2 else 0

theorem column_sum (Q : Stress.Tensor) (j : Fin 3) :
    Q *ᵥ Pi.single j 1 = ∑ i, Q i j • (Pi.single i 1 : Point 2) := by
  funext m
  simp [Finset.sum_apply,Pi.single_apply]

theorem turn_probe_sum (Q : Stress.Tensor) (b : Label) :
    turn Q (probe b) = ∑ c, label Q c b • probe c := by
  obtain ⟨s,j⟩ := b
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases s
  · have h₁ : ∑ i, label Q (1,i) (0,j) • probe (1,i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [label]
    change _ = _ + ∑ i, label Q (1,i) (0,j) • probe (1,i)
    rw [h₁,add_zero]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change Q *ᵥ Pi.single j 1 = _
      rw [column_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [label,probe]
    · rw [Prod.snd_sum]
      change Q.det • (Q *ᵥ (0 : Point 2)) = _
      rw [mulVec_zero,smul_zero]
      exact (Finset.sum_eq_zero fun i _ => by simp [probe]).symm
  · have h₀ : ∑ i, label Q (0,i) (1,j) • probe (0,i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [label]
    change _ = ∑ i, label Q (0,i) (1,j) • probe (0,i) + _
    rw [h₀,zero_add]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change Q *ᵥ (0 : Point 2) = _
      rw [mulVec_zero]
      exact (Finset.sum_eq_zero fun i _ => by simp [probe]).symm
    · rw [Prod.snd_sum]
      change Q.det • (Q *ᵥ Pi.single j 1) = _
      rw [column_sum,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [label,probe,smul_smul]

theorem moment_add (m x : Point 2) (p q : Probe) :
    moment m x (p + q) = moment m x p + moment m x q := by
  simp only [moment,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
  abel

/-- The pair coefficient as a multilinear form in its two probes. -/
def pairForm (A : Stress.Tensor) (x : Fin 2 → Point 2) :
    (Fin 2 → Probe) →ₘₗ[ℝ] ℝ where
  toFun p := pair A (x 0) (x 1) (p 0) (p 1)
  map_update_add' p i u v := by
    fin_cases i <;> simp [pair,moment_add,map_add,add_dotProduct,dotProduct_add] <;> ring
  map_update_smul' p i c u := by
    fin_cases i <;> simp [pair,smul_moment,map_smul,smul_dotProduct,dotProduct_smul] <;> ring

/-- The triangle coefficient as a multilinear form in its three probes. -/
def triangleForm (A : Stress.Tensor) (x : Fin 3 → Point 2) :
    (Fin 3 → Probe) →ₘₗ[ℝ] ℝ := by
  refine .mk' (fun p => triangle A x p) (fun p i u v => ?_) (fun p i c u => ?_)
  · fin_cases i <;> simp [triangle,edge,vertex,moment_add,add_dotProduct] <;> ring
  · fin_cases i <;> simp [triangle,edge,vertex,smul_moment,smul_dotProduct] <;> ring

private theorem expand {n : ℕ} (F : (Fin n → Probe) →ₘₗ[ℝ] ℝ) (Q : Stress.Tensor)
    (b : Fin n → Label) : F (fun k => turn Q (probe (b k))) =
      ∑ c : Fin n → Label, (∏ k, label Q (c k) (b k)) * F (probe ∘ c) := by
  rw [show (fun k => turn Q (probe (b k))) = fun k => ∑ c, label Q c (b k) • probe c from
    funext fun k => turn_probe_sum Q (b k),F.map_sum]
  exact Finset.sum_congr rfl fun c _ => F.map_smul_univ _ _

/-- The affine coefficient is an invariant contraction of its labels. -/
theorem weight_orthogonal {Q : Stress.Tensor} (hQ : Qᵀ * Q = 1) (n : ℕ) (A : Stress.Tensor)
    (x : Fin n → Point 2) (b : Fin n → Label) :
    Chain.weight n A x b = ∑ c : Fin n → Label, (∏ k, label Q (c k) (b k)) *
      Chain.weight n (Q * A * Qᵀ) (fun i => Q *ᵥ x i) c := by
  by_cases h₂ : n = 2
  · subst n
    rw [Chain.weight_two,← turn_pair hQ]
    exact expand (pairForm (Q * A * Qᵀ) fun i => Q *ᵥ x i) Q b
  by_cases h₃ : n = 3
  · subst n
    rw [Chain.weight_three,← turn_triangle hQ]
    exact expand (triangleForm (Q * A * Qᵀ) fun i => Q *ᵥ x i) Q b
  rw [Chain.weight_zero h₂ h₃]
  simp only [Chain.weight_zero h₂ h₃,mul_zero,Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
