module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table

/-! # Two white-table information terms and the approximation error

The first table compares the center tile with the distant spins.
The second compares the ring with the enlarged central box. The
same finite free measure and the same true pins occur in both. -/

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


open Scaling.Equator.Window
open Filter

def centralBox (c : Site) (L : ℕ) (v : Site) : Finset Site :=
  move (center c L v) (box (2 * width L))

def distantBox (c : Site) (L : ℕ) (v : Site) : Finset Site :=
  move (center c L v) (box (7 * width L)) \
    move (center c L v) (box ⌊(8:ℝ)/5 * width L⌋₊)

section

variable {I : Type} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site) (x : Profile)

def innerInfo : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law (center c L v) (5 * width L)
  let Y := whitePanel N ν r ω b j (innerRows N ω c L v j A) X x
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X) (Ramp.truth (tile c L v))
    (Ramp.truth (region c L J) ∪ Y.read) (Ramp.truth (distantBox c L v)))

def outerInfo : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law (center c L v) (5 * width L)
  let Y := whitePanel N ν r ω b j (outerRows N ω c L v j A) X x
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X) (Ramp.truth (ring c L v))
    (Ramp.truth (region c L J) ∪ Y.read) (Ramp.truth (centralBox c L v)))

end

def Residual (ν : Grid.Law) (k : ℕ) (W : Grid.Window) (D m ε : ℝ) : Prop :=
  ∀ᶠ ℓ : ℝ in atTop, ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), N.length b = ℓ →
    let L := ⌊m * ℓ⌋₊
    ∀ (j : I → Nets.Label) (A : Finset I) (c v : Site), Panel N r ω b j A c L v →
      ∀ w ∈ cell, ∀ J ∈ pinsets v, ∀ a : Coefficient,
        (∀ i, a i ∈ Set.Icc 0 (1 + Height.amplitude)) →
        let x : Profile := fun i => Height.Minimum.observe a (Height.point N.k N.D i - w)
        keptInfo N W ν r ω b j A c L v J x ≤ ENNReal.ofReal ε +
          innerInfo N ν r ω b j A c L v J x + outerInfo N ν r ω b j A c L v J x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
