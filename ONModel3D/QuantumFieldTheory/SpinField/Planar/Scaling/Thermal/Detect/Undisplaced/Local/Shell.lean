module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Instance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap

/-! The two shell bounds around one block for rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open Scaling.Equator.Window
open Filter

section

variable {I : Type} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site) (x : Profile)

variable (β) in
def innerInfo : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law β (center c L v) (5 * width L)
  let Y := whitePanel N ν r ω b j (innerRows N ω c L v j A) X x
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X) (Ramp.truth (tile c L v))
    (Ramp.truth (Block.region c L J) ∪ Y.read) (Ramp.truth (distantBox c L v)))

variable (β) in
def outerInfo : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law β (center c L v) (5 * width L)
  let Y := whitePanel N ν r ω b j (outerRows N ω c L v j A) X x
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X) (Ramp.truth (ring c L v))
    (Ramp.truth (Block.region c L J) ∪ Y.read) (Ramp.truth (centralBox c L v)))

end

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open Scaling.Equator.Window

namespace Band
open Stress.Fixed.Construction.Mesh.Root.Block.Band

variable {c v x : Site} {L : ℕ} {J : Finset Site}

theorem law_eq (c : Site) (L : ℕ) (v : Site) :
    law β (center c L v) (5 * width L) =
    volumeLaw β (move (center c L v) (box (20 * width L))) 0 (exterior 0) := by
  rw [law,show 4 * (5 * width L) = 20 * width L by omega]

variable (β) in
def info (ν : Grid.Law) (c : Site) (L : ℕ) (v : Site) (J : Finset Site)
    (e : Bool) (Y : Ramp.Panel) : ℝ≥0∞ :=
  let X := boxSum ν (width L)
  let μ := law β (center c L v) (5 * width L)
  ENNReal.ofReal (UniqueCFT.Entropy.cmi (Ramp.White.H μ X)
    (Ramp.truth (source c L v e)) (Ramp.truth (Block.region c L J) ∪ Y.read)
    (Ramp.truth (sink c L v e)))

section
variable {I : Type} (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site) (x : Profile)

theorem innerInfo_eq :
    innerInfo β N ν r ω b j A c L v J x =
      info β ν c L v J false
        (whitePanel N ν r ω b j (innerRows N ω c L v j A) (boxSum ν (width L)) x) := rfl

theorem outerInfo_eq :
    outerInfo β N ν r ω b j A c L v J x =
      info β ν c L v J true
        (whitePanel N ν r ω b j (outerRows N ω c L v j A) (boxSum ν (width L)) x) := by
  simp only [outerInfo,info]
  rw [UniqueCFT.Entropy.cmi_symm]
  rfl

end

end Band

end

section

variable {β : ℝ}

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
open Stress.Fixed.Construction.Mesh.Root.Block.Band

variable (β) in
def Offered (ν : Grid.Law) (n : ℕ) (M δ m : ℝ) (B : ℕ) (E : ℝ≥0∞) : Prop :=
  ∀ (y : Site) (σ : SpinConfiguration 2) (q : ℕ), (q = 1 ∨ q = 2) →
  ∀ L : ℝ, m ≤ L → L ≤ m ^ 3 →
  ∀ (P Q J S : Finset Site), P ⊆ move y (box (q * B)) →
    Disjoint Q (move y (box ⌊(8:ℝ) / 5 * (q * B : ℕ)⌋₊)) →
    Q ⊆ move y (box (7 * B)) → J ⊆ move y (box (7 * B)) →
    (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
    S ⊆ move y (box (7 * B)) →
  ∀ (a b : Fin n → ℝ) (d : Site → Fin n → ℝ) (Y : (Fin n → ℝ) → Scaling.Equator.Window.Ramp.Panel),
    Equator.Window.Ramp.Shell.Layout δ a b → Equator.Window.Ramp.Shell.Motion M L y (q * B) a b S d Y →
    let μ := volumeLaw β (move y (box (20 * B))) 0 σ
    (∫⁻ u in cube (Fin n), ENNReal.ofReal
      (UniqueCFT.Entropy.cmi (Scaling.Equator.Window.Ramp.White.H μ (boxSum ν B)) (Equator.Window.Ramp.truth P)
        (Equator.Window.Ramp.truth J ∪ (Y u).read) (Equator.Window.Ramp.truth Q))) ≤ E

variable (β) in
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
    Offered β ν n M (δ n) m (width L) (ENNReal.ofReal ε) →
    (∀ a : Coefficient, (∀ i, a i ∈ Set.Icc 0 (1 + Height.amplitude)) →
      let x : Profile := fun i => Height.Minimum.observe a (Mesh.Height.point N.k N.D i - w)
      keptInfo β N W ν r ω b j A c L v J x ≤ ENNReal.ofReal ε +
        innerInfo β N ν r ω b j A c L v J x + outerInfo β N ν r ω b j A c L v J x) →
    ENNReal.ofReal ((smallAt β N W ν r ω b j A c L v w J)^2) ≤
      Height.Minimum.price (scaleRadius m N.D) ^ (n+n) * (6 * ENNReal.ofReal ε)

end Band

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
