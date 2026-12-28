module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel

/-!
# A passive tensor read as a pair of magnetic legs

The cutoff is constant near every spectator. Its derivative sees
only the separated two-tensor word.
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

open Insertion.Radial (Index coefficient)
open Fixed.Shell.Visitor (labels)

def weight (V : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : Tensor :=
  fun a b => fderiv ℝ g x (axis a) * V x b

def double (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor) (l : Fin n → Fin 2)
    (y : Config 2 (n+1)) (D : Tensor) (x : Point 2) : ℝ :=
  G (n+2) (Fin.cons (.inr D) (Fin.cons (.inr A) (.inl ∘ l))) (Fin.cons x y)

def pairPoints (t : ℝ) (y : Config 2 (n+1)) (i : Index) : Config 2 (n+2) :=
  Multiple.pair t (y 0, Fin.tail y) i

def pairValue (K : Kernel 2) (Δ B t : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    (y : Config 2 (n+1)) : ℝ :=
  ∑ i : Index, coefficient Δ B t A i * K (n+2) (labels l i) (pairPoints t y i)

def pairWord (K : Kernel 2) (Δ B t : ℝ) (A : Tensor) (l : Fin n → Fin 2)
    (y : Config 2 (n+1)) (D : Tensor) (x : Point 2) : ℝ :=
  ∑ i : Index, coefficient Δ B t A i * word (Shear.Single.ordered K Δ B) D (labels l i)
    (Fin.cons x (pairPoints t y i))

def TensorLaw (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ {m : ℕ} (A : Tensor) (l : Fin m → Fin 2) {y : Config 2 (m+1)}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}, A.IsSymm → Function.Injective y →
    ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (g =ᶠ[𝓝 (y 0)] fun _ => 1) → (∀ j : Fin m, g =ᶠ[𝓝 (y j.succ)] fun _ => 0) →
      (∫ x, double G A l y (weight V g x) x) = atHead G A l y V

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
