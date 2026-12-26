module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster

/-! Recover the marked words on a region, then use all compactly
supported windows to determine the law of the random distribution. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision QFTInfra.Foundation

def Diagonal (μ η : FieldLaw 2) (D : Set (Point 2)) (T : RealTest →ₗ[ℝ] RealTest) : Prop :=
  ∀ A : Source, SupportedIn D A → ∀ n : ℕ, coefficient μ A n = coefficient η (T ∘ A) n

def Words (μ η : FieldLaw 2) (D : Set (Point 2)) (T : RealTest →ₗ[ℝ] RealTest) : Prop :=
  ∀ P N : List RealTest, (∀ f ∈ P, Local.Inside D f) → (∀ f ∈ N, Local.Inside D f) →
    moment μ P N = moment η (P.map T) (N.map T)

def Agrees (μ η : FieldLaw 2) (D : Set (Point 2)) : Prop :=
  ∀ A : Source, SupportedIn D A → ∀ n : ℕ, coefficient μ A n = coefficient η A n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
