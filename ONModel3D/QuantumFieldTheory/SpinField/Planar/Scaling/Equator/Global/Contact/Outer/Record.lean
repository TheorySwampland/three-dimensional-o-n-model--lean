module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Bracket

/-! Single compressions suffice for the bounded-product comparison.
Keep the joint and adjoint vectors in the larger space until taking
the lower bound for each quadratic term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open PulseWord.Algebra
open Loop.Time.Light.Lift (expect)
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H}

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

structure Record (l : Filter ι) (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H)
    {n : ℕ} (X : ∀ i, Fin n → Matrix (I i) (I i) ℝ)
    (Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  P : E →L[ℂ] H
  norm_le : ‖P‖ ≤ 1
  a : Fin n → H →L[ℂ] H
  b : Fin n → H →L[ℂ] H
  mem_a : ∀ j, a j ∈ A
  mem_b : ∀ j, b j ∈ B
  x : Fin n → E
  y : Fin n → E
  z : Fin n → E
  px : ∀ j, P (x j) = star (a j) Ω
  py : ∀ j, P (y j) = star (b j) Ω
  pz : ∀ j, P (z j) = a j (b j Ω)
  linear : ∀ j, Tendsto (fun i =>
      expect (ρ i) ((X i j).map Complex.ofReal ⊗ₖ (Y i j).map Complex.ofReal))
    l (𝓝 (inner ℂ Ω (a j (b j Ω))))
  joint : ∀ j k, Tendsto (fun i =>
      expect (ρ i) ((star ((X i j).map Complex.ofReal) * (X i k).map Complex.ofReal) ⊗ₖ
        (star ((Y i j).map Complex.ofReal) * (Y i k).map Complex.ofReal)))
    l (𝓝 (inner ℂ (z j) (z k)))
  left : ∀ j k, Tendsto (fun i =>
      expect (traceRight (ρ i)) ((X i j).map Complex.ofReal * star ((X i k).map Complex.ofReal)))
    l (𝓝 (inner ℂ (x j) (x k)))
  right : ∀ j k, Tendsto (fun i =>
      expect (traceLeft (ρ i)) ((Y i j).map Complex.ofReal * star ((Y i k).map Complex.ofReal)))
    l (𝓝 (inner ℂ (y j) (y k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
