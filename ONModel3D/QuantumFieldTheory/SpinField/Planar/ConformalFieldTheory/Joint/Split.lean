module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-! # Point splittings in the presence of both conserved fields

A current is the limit of an antisymmetric magnetic pair and the stress
tensor is the limit of six magnetic pairs. In both cases the remaining
insertions are arbitrary, so that one slot can be replaced at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter
open scoped Topology ContDiff

/-- A component of the spin field. -/
def spin (i : Fin 2) : Label := .inl (Current.spin i)

/-- The angular current contracted with a vector. -/
def axial (v : Point 2) : Label := .inl (.inr ((), v))

/-- One determinant at half-width h replaces a current at the first
position. The first spin is at the negative end of the axis. -/
def splitPair (G : Mixed) (Δ B h : ℝ) (v : Point 2) {n : ℕ} (l : Fin n → Label)
    (x : Config 2 (n+1)) : ℝ :=
  let u := h • v
  (2*h)^(2*Δ-2) / (8*Real.pi*B) *
    (G (n+2) (Fin.cons (spin 0) (Fin.cons (spin 1) l))
        (Fin.cons (x 0 - u) (Fin.cons (x 0 + u) (Fin.tail x))) -
      G (n+2) (Fin.cons (spin 1) (Fin.cons (spin 0) l))
        (Fin.cons (x 0 - u) (Fin.cons (x 0 + u) (Fin.tail x))))

/-- Six magnetic pairs at half-width h replace a stress tensor at the
first position. -/
def splitTensor (G : Mixed) (Δ B h : ℝ) (A : Stress.Tensor) {n : ℕ} (l : Fin n → Label)
    (x : Config 2 (n+1)) : ℝ :=
  (-(3*Δ) / (8*Real.pi*B)) * ((2*h)^(2*Δ-3) / 2) *
    ∑ k : Fin 3, ∑ s : Bool,
      let u := h • Stress.faceDirection k s
      Stress.weight A k s * ∑ i : Fin 2,
        G (n+2) (Fin.cons (spin i) (Fin.cons (spin i) l))
          (Fin.cons (x 0 + u) (Fin.cons (x 0 - u) (Fin.tail x)))

/-- A smooth symmetric family that extends the current kernel P and the
stress kernel Q. Either conserved field can be split into magnetic pairs
against all other insertions, uniformly on compact sets of distinct
points, with every position derivative and in every direction. -/
structure IsSplit (Δ Bj Bt : ℝ) (P : Current.Mixed) (Q : ScalarStressKernel 2 (Fin 2))
    (G : Mixed) : Prop where
  smooth : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}
  permutation : ∀ n l (x : Config 2 n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x
  spinLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Current.SpinVector => G n (Function.update l i (.inl (.inl v))) x)
  currentLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Point 2 => G n (Function.update l i (axial v)) x)
  tensorLinear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun A : Frame 2 => G n (Function.update l i (.inr A)) x)
  tensorReduced : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    (∀ A : Frame 2, G n (Function.update l i (.inr A.transpose)) x =
      G n (Function.update l i (.inr A)) x) ∧ G n (Function.update l i (.inr 1)) x = 0
  currents : ∀ n l (x : Config 2 n), Function.Injective x →
    CurrentStressKernel.currents G n l x = P n l x
  tensors : ∀ n l (x : Config 2 n), Function.Injective x → stress G n l x = Q n l x
  pair : ∀ n (l : Fin n → Label) (I : List (Fin (n+1) × Fin 3)) (A : Set (Config 2 (n+1))),
    IsCompact A → (∀ x ∈ A, Function.Injective x) → ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ v : Point 2, radius v = 1 → ∀ x ∈ A,
        |partialDerivatives I (splitPair G Δ Bj h v l) x -
          partialDerivatives I (G (n+1) (Fin.cons (axial v) l)) x| < ε
  quad : ∀ n (l : Fin n → Label) (T : Stress.Tensor), T.IsSymm →
    ∀ (I : List (Fin (n+1) × Fin 3)) (A : Set (Config 2 (n+1))),
    IsCompact A → (∀ x ∈ A, Function.Injective x) → ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x ∈ A, |partialDerivatives I (splitTensor G Δ Bt h T l) x -
        partialDerivatives I (G (n+1) (Fin.cons (.inr T) l)) x| < ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
