module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match

/-!
# Local inputs for an observed terminal band

The latent state can retain the microscopic spins. Only its posterior
needs a spatial update rule. Given the observed letters and the latent
state, each endpoint may use private randomness. The near kernel may
in particular retain the complete history in the near blocks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Gap.Report (Test)
open scoped ProbabilityTheory

def domain (n : ℕ) := box (n-4)

def rim (n : ℕ) := box n \ domain n

def depth (m n : ℕ) := (n-m)/16

variable {Λ Ω U V Y : Type} [MeasurableSpace Λ] [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {D A : Finset Site}

/-- A posterior update that keeps the observed law, reads the inner
kernel on A, and leaves the outer kernel fixed. -/
structure Endpoints (P : Probe.World Λ D) (ρ : Measure Λ)
    (A : Finset Site) (l : Kernel Λ U) (r : Kernel Λ V) : Prop where
  stationary : ∀ {f : Λ → ℝ} {d : ℝ}, Test f d →
    (∫ σ, P.mean D σ f ∂ρ) = ∫ σ, f σ ∂ρ
  near : ∀ σ τ, (∀ u ∈ A, P.agree u σ τ) → l σ = l τ
  far : ∀ᵐ σ ∂ρ, ∀ᵐ τ ∂(P.law D σ).toMeasure, r τ = r σ

variable [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]

/-- The local errors are charged in the original joint law. The
product estimate is imposed only for well separated blocks in the
observed region. -/
structure Realization (Λ : Type) [MeasurableSpace Λ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (z : Ω → V)
    (R : Ω → Y) (m n : ℕ) (ε : ℝ) where
  posterior : Kernel Y Λ
  markov : IsMarkovKernel posterior
  world : Y → Probe.World Λ (domain n)
  left : Y → Kernel Λ U
  right : Y → Kernel Λ V
  left_markov : ∀ y, IsMarkovKernel (left y)
  right_markov : ∀ y, IsMarkovKernel (right y)
  joint : ∀ᵐ y ∂μ.map R, condDistrib (fun a => (x a,z a)) R μ y =
    (left y ×ₖ right y) ∘ₘ posterior y
  endpoints : ∀ᵐ y ∂μ.map R,
    Endpoints (world y) (posterior y) (box m) (left y) (right y)
  measurable : ∀ v ∈ domain n, Measurable fun p : Y × Λ => (world p.1).score v p.2
  product : ∀ S : Finset Site, S ⊆ domain n →
    (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
    (∫ p, ∏ v ∈ S, (world p.1).score v p.2 ∂μ.map R ⊗ₘ posterior) ≤ ε ^ S.card

/-- Short bands use the unit bound on total variation. -/
def Data (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (z : Ω → V)
    (R : Ω → Y) (m n : ℕ) (ε : ℝ) : Prop :=
  m+16 ≤ n → ∃ (Λ : Type) (_ : MeasurableSpace Λ),
    Nonempty (Realization Λ μ x z R m n ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
