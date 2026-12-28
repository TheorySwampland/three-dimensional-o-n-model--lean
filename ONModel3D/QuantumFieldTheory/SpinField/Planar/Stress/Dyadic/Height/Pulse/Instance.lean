module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition

/-! # The finite comparison used for the choice of parameters

Only one value of the block multiplier and one physical block
width occur in the finite shell premise. The large-scale limits
are taken after both sides of the panel have been combined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open Scaling.Equator.Window.Ramp (truth)
open Scaling.Equator.Window.Ramp.Shell
open Displacement.Report

namespace Band

def Offered (ν : Grid.Law) (n : ℕ) (M δ m : ℝ) (B : ℕ) (E : ℝ≥0∞) : Prop :=
  ∀ (y : Site) (σ : SpinConfiguration 2) (q : ℕ), (q = 1 ∨ q = 2) →
  ∀ L : ℝ, m ≤ L → L ≤ m ^ 3 →
  ∀ (P Q J S : Finset Site), P ⊆ move y (box (q * B)) →
    Disjoint Q (move y (box ⌊(8:ℝ) / 5 * (q * B : ℕ)⌋₊)) →
    Q ⊆ move y (box (7 * B)) → J ⊆ move y (box (7 * B)) →
    (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
    S ⊆ move y (box (7 * B)) →
  ∀ (a b : Fin n → ℝ) (d : Site → Fin n → ℝ) (Y : (Fin n → ℝ) → Scaling.Equator.Window.Ramp.Panel),
    Layout δ a b → Motion M L y (q * B) a b S d Y →
    let μ := volumeLaw betaChi (move y (box (20 * B))) 0 σ
    (∫⁻ u in cube (Fin n), ENNReal.ofReal
      (UniqueCFT.Entropy.cmi (Scaling.Equator.Window.Ramp.White.H μ (boxSum ν B)) (truth P)
        (truth J ∪ (Y u).read) (truth Q))) ≤ E

def Obtains (ν : Grid.Law) (M : ℝ) (δ : ℕ → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (w : Point 2) (J : Finset Site) (n : ℕ) (m ε : ℝ),
    Panel N r ω b j A c L v → J ∈ pinsets v → 1 ≤ L → 1 ≤ m →
    L = ⌊m * N.length b⌋₊ → 0 < N.D →
    (∀ d, N.length d ≤ (3:ℝ)/10 * width L) → 3 ≤ δ n * width L →
    2 * (N.length b / N.k) + 16 * (N.length b * N.D) ≤ δ n * width L / 3 →
    m ≤ boxSum ν (width L) / boxSum ν (2 * ⌊N.length b⌋₊) →
    boxSum ν (width L) / boxSum ν (2 * ⌊N.length b⌋₊) ≤ m^3 →
    Offered ν n M (δ n) m (width L) (ENNReal.ofReal ε) →
    (∀ a : Coefficient, (∀ i, a i ∈ Set.Icc 0 (1 + Height.amplitude)) →
      let x : Profile := fun i => Height.Minimum.observe a (Height.point N.k N.D i - w)
      keptInfo N W ν r ω b j A c L v J x ≤ ENNReal.ofReal ε +
        innerInfo N ν r ω b j A c L v J x + outerInfo N ν r ω b j A c L v J x) →
    ENNReal.ofReal ((smallAt N W ν r ω b j A c L v w J)^2) ≤
      price (scaleRadius m N.D) ^ (n+n) * (6 * ENNReal.ofReal ε)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
