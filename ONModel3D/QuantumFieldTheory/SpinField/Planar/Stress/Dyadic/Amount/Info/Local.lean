module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.World
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Projection
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# A local test for the posterior on a single block

The first kernel includes the boundary spins of the outer ring.
The reference conditions the actual free cube on the previously
revealed interior blocks and the same local reports. Both kernels
are projected to the central tile before taking total variation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open StatisticalMechanics.FixedCenter.Five

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site)

local instance : Nonempty (SpinConfiguration 2) := ⟨exterior 0⟩

def baseline : Kernel (Pattern 2 (region c L J)) (SpinConfiguration 2) :=
  condDistrib id (read (region c L J)) (law (center c L v) (5 * width L)).toMeasure

instance baseline_markov : IsMarkovKernel (baseline c L v J) := by
  unfold baseline
  infer_instance

def referencePrior (σ : SpinConfiguration 2) : Grid.Law :=
  ⟨baseline c L v J (read (region c L J) σ),inferInstance⟩

def pinned (σ : SpinConfiguration 2) : Grid.Law :=
  conditioned S hS y (ball c L v 3 \ region c L J) σ

def reference (σ : SpinConfiguration 2) : Grid.Law :=
  ⟨Heat.post (referencePrior c L v J σ).toMeasure (table S) 1 y,
    Heat.probability_post _ (measurable_table hS) one_pos y⟩

def localGap (σ : SpinConfiguration 2) : ℝ :=
  tvDist ((pinned c L S hS y v J σ).toMeasure.map (read (tile c L v)))
    ((reference c L S hS y v J σ).toMeasure.map (read (tile c L v)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
