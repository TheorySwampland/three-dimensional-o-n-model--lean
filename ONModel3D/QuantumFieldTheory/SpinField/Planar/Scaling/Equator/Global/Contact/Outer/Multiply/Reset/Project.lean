module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Paired
import Mathlib.Tactic.Ring

/-! At fixed rings and exterior pattern the exact conditional state is a
rank-one projection. The regularized replacement is a rank-at-most-one
contraction with a tensor-product reference and diagonal coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator Kronecker

variable {X Y U V Z I J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (p : Matrix ((X × U) × (Y × V)) Z ℝ)

def sliceAmplitude (u : U) (v : V) (z : Z) (w : X × Y) :=
  Real.sqrt (p ((w.1,u),(w.2,v)) z / ringWeight p u v z)

def sliceProject (u : U) (v : V) (z : Z) : Matrix (X × Y) (X × Y) ℂ :=
  realOuter (sliceAmplitude p u v z)

def pairedProject (a : X × U → I) (b : Y × V → J) (r : ℝ)
    (u : U) (v : V) (z : Z) : Matrix (X × Y) (X × Y) ℂ :=
  realOuter fun w => pairedAmplitude p a b r u v z w.1 w.2

def pairedScale (a : X × U → I) (b : Y × V → J) (r : ℝ)
    (u : U) (v : V) (z : Z) (w : X × Y) : ℝ :=
  Real.sqrt (labelProbability p a b u v z (a (w.1,u)) (b (w.2,v))) /
    Real.sqrt (labelMass (Label.left p) a u (a (w.1,u)) + r) /
    Real.sqrt (labelMass (Label.right p) b v (b (w.2,v)) + r)

theorem pairedAmplitude_factor (a : X × U → I) (b : Y × V → J) (r : ℝ)
    (u : U) (v : V) (z : Z) (x : X) (y : Y) :
    pairedAmplitude p a b r u v z x y =
      Real.sqrt (conditional (Label.left p) u x) *
        Real.sqrt (conditional (Label.right p) v y) * pairedScale p a b r u v z (x,y) := by
  simp only [pairedAmplitude,pairedScale,div_eq_mul_inv]
  ring

variable [DecidableEq X] [DecidableEq Y]

theorem pairedProject_factor (a : X × U → I) (b : Y × V → J) (r : ℝ)
    (u : U) (v : V) (z : Z) :
    pairedProject p a b r u v z =
      diagonal (fun w => (pairedScale p a b r u v z w : ℂ)) *
        (((Clamp.reference (conditional (Label.left p) u)).map Complex.ofReal) ⊗ₖ
          ((Clamp.reference (conditional (Label.right p) v)).map Complex.ofReal)) *
        diagonal (fun w => (pairedScale p a b r u v z w : ℂ)) := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [pairedProject,realOuter,Matrix.of_apply,pairedAmplitude_factor,
    mul_diagonal,diagonal_mul,Matrix.kronecker_apply,Matrix.map_apply,Clamp.reference,
    Complex.ofReal_mul]
  ring

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V]
    [DecidableEq X] [DecidableEq Y] in
theorem sliceProject_star (u : U) (v : V) (z : Z) :
    star (sliceProject p u v z) = sliceProject p u v z :=
  realOuter_star _

omit [DecidableEq X] [DecidableEq Y] in
theorem pairedProject_star (a : X × U → I) (b : Y × V → J) (r : ℝ)
    (u : U) (v : V) (z : Z) :
    star (pairedProject p a b r u v z) = pairedProject p a b r u v z :=
  realOuter_star _

variable {p}

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V]
    [DecidableEq X] [DecidableEq Y] in
theorem sliceAmplitude_norm_sq (hp : ∀ w z, 0 ≤ p w z) (u : U) (v : V) (z : Z) :
    ‖amplitudeVector (sliceAmplitude p u v z)‖ ^ 2 =
      ringWeight p u v z / ringWeight p u v z := by
  rw [amplitudeVector_norm_sq,Fintype.sum_prod_type]
  have h (x : X) (y : Y) := Real.sq_sqrt
    (div_nonneg (hp ((x,u),(y,v)) z) (ringWeight_nonneg hp u v z))
  simp_rw [sliceAmplitude,h,← Finset.sum_div]
  rfl

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V]
    [DecidableEq X] [DecidableEq Y] in
theorem sliceAmplitude_norm_le (hp : ∀ w z, 0 ≤ p w z) (u : U) (v : V) (z : Z) :
    ‖amplitudeVector (sliceAmplitude p u v z)‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow,sliceAmplitude_norm_sq hp]
  by_cases h : ringWeight p u v z = 0
  · simp [h]
  exact (div_self h).le

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V] in
theorem sliceProject_norm (hp : ∀ w z, 0 ≤ p w z) (u : U) (v : V) (z : Z) :
    ‖sliceProject p u v z‖ ≤ 1 :=
  norm_realOuter_le_one (sliceAmplitude_norm_le hp u v z)

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V] in
theorem sliceProject_mul (hp : ∀ w z, 0 ≤ p w z) (u : U) (v : V) (z : Z) :
    sliceProject p u v z * sliceProject p u v z = sliceProject p u v z := by
  by_cases h : ringWeight p u v z = 0
  · have hz : sliceProject p u v z = 0 := by
      ext x y
      simp [sliceProject,realOuter,sliceAmplitude,h]
    rw [hz,zero_mul]
  have hnorm : ‖amplitudeVector (sliceAmplitude p u v z)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,sliceAmplitude_norm_sq hp]
    exact div_self h
  apply (toEuclideanCLM (𝕜 := ℂ) (n := X × Y)).injective
  rw [map_mul]
  change toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (realOuter _) *
    toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (realOuter _) =
      toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (realOuter _)
  rw [toEuclideanCLM_realOuter]
  exact isIdempotentElem_rankOne_self (𝕜 := ℂ) hnorm

variable [Fintype I] [Fintype J]

omit [DecidableEq X] [DecidableEq Y] in
theorem pairedAmplitudeVector_norm_le (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (u : U) (v : V) (z : Z) :
    ‖amplitudeVector (fun w : X × Y => pairedAmplitude p a b r u v z w.1 w.2)‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow,amplitudeVector_norm_sq,Fintype.sum_prod_type]
  exact pairedAmplitude_norm_sq_le hp a b hr u v z

theorem pairedProject_norm (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (u : U) (v : V) (z : Z) : ‖pairedProject p a b r u v z‖ ≤ 1 :=
  norm_realOuter_le_one (pairedAmplitudeVector_norm_le hp a b hr u v z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
