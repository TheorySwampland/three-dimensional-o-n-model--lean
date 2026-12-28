module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

/-!
# Local and total actions on a stress tensor

The tensor is at the head of the magnetic word. The spin part
differentiates conjugation by the orthogonal frame.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open scoped Topology ContDiff

namespace StressAction

variable {n : ℕ}

def rotation (V : Point 2 → Point 2) (o : Point 2) : Tensor :=
  Matrix.of fun a b => (jac V o a b - jac V o b a) / 2

def bracket (V : Point 2 → Point 2) (o : Point 2) (A : Tensor) : Tensor :=
  rotation V o * A - A * rotation V o

def word (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor) (l : Fin n → Fin 2) :
    Config 2 (n+1) → ℝ :=
  G (n+1) (Fin.cons (.inr A) (.inl ∘ l))

def atHead (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor) (l : Fin n → Fin 2)
    (z : Config 2 (n+1)) (V : Point 2 → Point 2) : ℝ :=
  fderiv ℝ (word G A l) z (Pi.single 0 (V (z 0))) +
    (∑ b, jac V (z 0) b b) * word G A l z + word G (bracket V (z 0) A) l z

def MagneticIdentity (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m} {V : Point 2 → Point 2},
    Function.Injective y → ContDiff ℝ ∞ V → Killing V →
      (∑ i, localAction Δ (K m l) y V i) = 0

def TensorIdentity (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ {m : ℕ} (A : Tensor) (l : Fin m → Fin 2) {y : Config 2 (m+1)} {V : Point 2 → Point 2},
    Function.Injective y → ContDiff ℝ ∞ V → Killing V →
      atHead G A l y V + (∑ i : Fin m, localAction Δ (word G A l) y V i.succ) = 0

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
