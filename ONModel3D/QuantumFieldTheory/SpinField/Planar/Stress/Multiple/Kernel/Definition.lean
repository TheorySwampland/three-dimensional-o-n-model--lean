module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-!
# A canonical kernel with two independent limits

Fix the physical half-separation and take the lattice limit first.
The second limit sends the common physical half-separation to zero.
Each matrix is symmetrized before the finite-width observation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

def factor (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ)
    (s : Fin 2 ⊕ Tensor) (x : Site) : Observable :=
  match s with
  | .inl i => fun σ => (z (integerMesh j)).val * (σ x).val i
  | .inr A => fun σ =>
    physical Δ B z (integerMesh j) (width (r / Real.sqrt 2) (integerMesh j))
      (Splitting.symmetricPart A) (QFTInfra.LatticeMaximalCorrelation.translate x σ)

def product (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B r : ℝ) (j : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (u : Fin n → Site) : ℝ :=
  ∫ σ, ∏ i, factor z Δ B r j (l i) (u i) σ ∂ν.toMeasure

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B r : ℝ) : ScalarStressKernel 2 (Fin 2) :=
  fun _ l v => limUnder atTop fun j => product ν z Δ B r j l (meshSite j ∘ v)

def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) : ScalarStressKernel 2 (Fin 2) :=
  fun n l v => limUnder (𝓝[>] (0:ℝ)) fun r => read ν z Δ B r n l v

def LatticeLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : ℕ → Fin n → Site,
    Tendsto (fun j => position (integerMesh j) ∘ u j) atTop (𝓝 v) →
    Tendsto (fun j => product ν z Δ B r j l (u j)) atTop (𝓝 (read ν z Δ B r n l v))

def WidthLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n) : Prop :=
  Tendsto (fun r => read ν z Δ B r n l v) (𝓝[>] 0) (𝓝 (kernel ν z Δ B n l v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
