module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law.Definition

/-!
# Local charges in a common limit

The physical polarization is the sum of a matrix unit and its
transpose, including on the diagonal. A factor of one half appears
in both the active contraction and the variation of the passive slot.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

def T (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (A : Tensor) (x : Point 2) : ℝ :=
  ∑ a, ∑ b, A a b / 2 * H (m+1) (Fin.cons (τ (a,b)) l) (Fin.cons x y)

def weight (V : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : Tensor :=
  fun a b => fderiv ℝ g x (axis a) * V x b

def charge (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V : Point 2 → Point 2) (g : Point 2 → ℝ) : ℝ :=
  ∫ x, T H τ l y (weight V g x) x

def skew (V : Point 2 → Point 2) (x : Point 2) : Tensor :=
  fun a b => (jac V x a b - jac V x b a) / 2

def variation (V : Point 2 → Point 2) (x : Point 2) (A : Tensor) : Tensor :=
  skew V x * A - A * skew V x

def tensorAction (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V : Point 2 → Point 2) (i : Fin m) (A : Tensor) : ℝ :=
  fderiv ℝ (H m l) y (Pi.single i (V (y i))) +
    (∑ a, jac V (y i) a a) * H m l y +
    ∑ a, ∑ b, variation V (y i) A a b / 2 * H m (Function.update l i (τ (a,b))) y

def Empty (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m} {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective y → ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ i, g =ᶠ[𝓝 (y i)] fun _ => 0) → charge H τ l y V g = 0

def Magnetic (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (σ : Fin 2 → ι) (Δ : ℝ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    (i : Fin m) (c : Fin 2), l i = σ c →
    Function.Injective y → ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (g =ᶠ[𝓝 (y i)] fun _ => 1) → (∀ j, j ≠ i → g =ᶠ[𝓝 (y j)] fun _ => 0) →
    charge H τ l y V g = localAction Δ (H m l) y V i

def StressLaw (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    (i : Fin m) (s : Fin 3 × Fin 3), l i = τ s →
    Function.Injective y → ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (g =ᶠ[𝓝 (y i)] fun _ => 1) → (∀ j, j ≠ i → g =ᶠ[𝓝 (y j)] fun _ => 0) →
    charge H τ l y V g = tensorAction H τ l y V i (Insertion.pair s)

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
