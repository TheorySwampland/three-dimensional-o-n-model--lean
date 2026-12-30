module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product

/-! The effect of a fourth ring on one block, at an arbitrary coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open StatisticalMechanics.FixedCenter.Five

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site)

local instance : Nonempty (SpinConfiguration 2) := ⟨exterior 0⟩

variable (β) in
def baseline : Kernel (Pattern 2 (region c L J)) (SpinConfiguration 2) :=
  condDistrib id (LayerBridge.Exterior.read (region c L J)) (law β (center c L v) (5 * width L)).toMeasure

instance baseline_markov : IsMarkovKernel (baseline β c L v J) := by
  unfold baseline
  infer_instance

variable (β) in
def referencePrior (σ : SpinConfiguration 2) : Grid.Law :=
  ⟨baseline β c L v J (LayerBridge.Exterior.read (region c L J) σ),inferInstance⟩

variable (β) in
def pinned (σ : SpinConfiguration 2) : Grid.Law :=
  Posterior.conditioned β S hS y (ball c L v 3 \ region c L J) σ

variable (β) in
def reference (σ : SpinConfiguration 2) : Grid.Law :=
  ⟨Heat.post (referencePrior β c L v J σ).toMeasure (table S) 1 y,
    Heat.probability_post _ (measurable_table hS) one_pos y⟩

variable (β) in
def localGap (σ : SpinConfiguration 2) : ℝ :=
  tvDist ((pinned β c L S hS y v J σ).toMeasure.map (LayerBridge.Exterior.read (tile c L v)))
    ((reference β c L S hS y v J σ).toMeasure.map (LayerBridge.Exterior.read (tile c L v)))

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) {I U : Type} [Fintype I] [MeasurableSpace U]
    {S : U → I × Fin 2 → Observable} {y : U → I × Fin 2 → ℝ}
    {z : U → SpinConfiguration 2}

theorem localGap_test (v : Site) (J : Finset Site)
    (hS : ∀ u i, Measurable (S u i))
    (hm : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hy : Measurable y) (hz : Measurable z) :
    Gap.Report.Test (fun u => localGap β c L (S u) (hS u) (y u) v J (z u)) 2 := by
  let D := ball c L v 3 \ region c L J
  let A := tile c L v
  let μ := fun u => updateLaw β D (z u)
  let ν := fun u => referencePrior β c L v J (z u)
  have ha := (LayerBridge.Exterior.continuous_read (N := 2) A).measurable
  let F : U → SpinConfiguration 2 → Pattern 2 A := fun _ => LayerBridge.Exterior.read A
  have hf : Measurable (Function.uncurry F) := ha.comp measurable_snd
  let κ : Kernel U (Pattern 2 A) :=
    ⟨fun u => Posterior.image (μ u) (S u) (y u) (F u),
      Height.Distance.image_measurable (P := μ) (F := F)
        ((specification 2 β D).comap z hz) (fun _ => rfl) hm hy hf⟩
  let η : Kernel U (Pattern 2 A) :=
    ⟨fun u => Posterior.image (ν u) (S u) (y u) (F u),
      Height.Distance.image_measurable (P := ν) (F := F)
        ((baseline β c L v J).comap (fun u => LayerBridge.Exterior.read (region c L J) (z u))
          ((LayerBridge.Exterior.continuous_read _).measurable.comp hz)) (fun _ => rfl) hm hy hf⟩
  have : IsMarkovKernel κ := ⟨fun u => image_probability (μ u) (hS u) (y u) ha⟩
  have : IsMarkovKernel η := ⟨fun u => image_probability (ν u) (hS u) (y u) ha⟩
  exact Gap.Report.variation_test κ η

theorem localGap_fixed (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site) :
    Gap.Report.Test (localGap β c L S hS y v J) 2 :=
  localGap_test c L (S := fun _ => S) (z := id) (y := fun _ => y)
    v J (fun _ => hS) (fun i => (hS i).comp measurable_snd)
    measurable_const measurable_id

theorem localGap_nonneg (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site) (σ : SpinConfiguration 2) :
    0 ≤ localGap β c L S hS y v J σ := tvDist_nonneg

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open scoped ProbabilityTheory ENNReal
open InformationTheory

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

local notation "X" => SpinConfiguration 2 × (I × Fin 2 → ℝ)

variable (β) in
def dataLaw (I : Type) [Fintype I] : Measure (SpinConfiguration 2 × (I × Fin 2 → ℝ)) :=
  (law β (center c L v) (5 * width L)).toMeasure.prod (Grid.noise I)

instance dataLaw_probability (I : Type) [Fintype I] : IsProbabilityMeasure (dataLaw β c L v I) := by
  unfold dataLaw
  infer_instance

variable (β) in
def meanGap : ℝ :=
  ∫ p, localGap β c L S hS (output S p) v J p.1 ∂dataLaw β c L v I

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance

variable {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)

variable (β) in
def smallAt (c : Site) (L : ℕ) (v : Site) (w : Point 2) (J : Finset Site) : ℝ :=
  ∫ η, meanGap β c L (kept N W ν r ω b j A (Height.level N.k N.D (w,η)))
    (kept_measurable N W ν r ω b j A _) v J ∂Height.uniform

variable (β) in
/-- Local smallness at one mesh length in one row. -/
def LocalAt (ν : Grid.Law) (k : ℕ) (W : Grid.Window) (D m ξ ℓ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets), N.k = k → N.D = D →
    ∀ (r : ℕ) (ω : Nets.Sample) (b : Bool), N.length b = ℓ →
    let L := ⌊m * ℓ⌋₊
    ∀ (j : I → Nets.Label) (A : Finset I) (c v : Site), Panel N r ω b j A c L v →
      ∀ w ∈ Root.cell, ∀ J ∈ pinsets v, smallAt β N W ν r ω b j A c L v w J ≤ ξ

/-- Local smallness for a fixed block multiplier and a fixed design in all
rows, when the mesh length is a small part of the correlation length. -/
def LocalEstimate (k : ℕ) (W : Grid.Window) (D m ξ θ : ℝ) : Prop :=
  ∀ᶠ ℓ : ℝ in atTop, ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ℓ * Thermal.m β ≤ θ →
    LocalAt β ν k W D m ξ ℓ

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
