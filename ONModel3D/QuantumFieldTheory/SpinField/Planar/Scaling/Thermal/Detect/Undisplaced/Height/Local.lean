module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! The conditional law of a table at fixed heights near one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (p : Part)

variable (β) in
def fixedChange (ω : Sample) (k : Nets.Label) (S : Finset Nets.Label) (hk : k ∉ S) : ℝ :=
  let F (T : Finset Nets.Label) := fun u : ↥T × Fin 2 =>
    W.channel ν r N.k (N.length u.1.val.1) ω.1 (N.height ω u.1) (N.point ω u.1) none u.2
  let V (T : Finset Nets.Label) := fun (i : ↥T) (b : Posterior.Axis) (c : Fin 2) =>
    N.factor k i b • W.channel ν r N.k (N.length i.val.1) ω.1
      (N.height ω i) (N.point ω i) (some b) c
  let z := fun i : ↥S => (N.length k.1)⁻¹ • (N.point ω i - N.point ω k)
  let e := (Finset.subtypeInsertEquivOption hk).symm
  Chain.Table.affineCost z (polarization p) (Chain.Table.changeDistance β ν r e
    (F (insert k S)) (V (insert k S)) (F S) (V S))

theorem affineChange_eq (ω : Sample) (k : Nets.Label) {S : Finset Nets.Label}
    (h : N.patch ω k = S) (hk : k ∉ S) :
    (Nets.affineChange β N) W ν r p ω k = (Nets.fixedChange β N) W ν r p ω k S hk := by
  subst S
  rfl

theorem affineChange_replaceHeight (a : Bool) (ω : Sample) (k : Nets.Label) (η : Height.Label) :
    (Nets.affineChange β N) W ν r p (replaceHeight a ω η) k =
      Chain.Table.affineCost (N.patchTable W ν r ω k).pos (polarization p)
        (Height.Distance.distance β ν r (N.insertEquiv ω k)
          (N.family W ν r ω k a (insert k (N.patch ω k)))
          (N.family W ν r ω k a (N.patch ω k)) (Height.level N.k N.D η)) := by
  rw [(Nets.affineChange_eq N) W ν r p _ k (N.patch_replaceHeight a ω η k) (N.not_mem_patch ω k)]
  simp only [fixedChange,N.point_replaceHeight,N.height_replaceHeight,rotation_replaceHeight]
  rfl

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (p : Part)

theorem integrable_affineChange_height (a : Bool) (ω : Sample) (k : Nets.Label) :
    Integrable (fun η => (Nets.affineChange β N) W ν r p (replaceHeight a ω η) k)
      Height.law.toMeasure := by
  simp_rw [(Nets.affineChange_replaceHeight N)]
  apply integrable_cost
  exact fun j b => Height.Distance.distance_integrable ν r _ _ _ N.k N.D j (0,b)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Endpoint

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Height Stress.Fixed.Construction.Mesh.Height.Endpoint

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {I K : Type} [Fintype I] [Fintype K]
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : K × Fin 2 → Observable} {W : K → Axis → Fin 2 → Observable}

variable (β) in
def wall (r : ℕ) (hS : ∀ u, Measurable (S u)) :
    Kernel (Source I) (SpinConfiguration 2) :=
  posteriorKernel (P := fun p : Source I => updateLaw β (box (r-1)) p.1)
    ((specification 2 β (box (r-1))).comap Prod.fst measurable_fst)
    (fun _ => rfl) hS (q := id) measurable_id

instance wall_markov (r : ℕ) (hS : ∀ u, Measurable (S u)) :
    IsMarkovKernel (wall β r hS) := by
  exact posterior_markov (P := fun p : Source I => updateLaw β (box (r-1)) p.1)
    ((specification 2 β (box (r-1))).comap Prod.fst measurable_fst)
    (fun _ => rfl) hS (q := id) measurable_id

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Endpoint
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Height Stress.Fixed.Construction.Mesh.Height.Variation

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {I E : Type} [Fintype I] [MeasurableSpace E] {r : ℕ}
    {S : I × Fin 2 → Observable} {X : Observable} {F : SpinConfiguration 2 → E}

variable (β) in
def prior (r : ℕ) (σ : SpinConfiguration 2) : Grid.Law :=
  updateLaw β (box (r-1)) σ

theorem local_posterior (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hX : Measurable X)
    (hx : DependsOn X (box r : Set Site)) (y : Noise I) :
    DependsOn (fun σ => posterior (prior β r σ) S y X) (cubeWall r : Set Site) := by
  have hm := measurable_likelihood hS y
  have hp : DependsOn (likelihood S y) (box r : Set Site) := by
    intro σ τ he
    simp only [likelihood,fun u => hs u he]
  have hq : DependsOn (fun σ => X σ * likelihood S y σ) (box r : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hx he) (hp he)
  intro σ τ he
  exact congrArg₂ (· / ·)
    (wall_dependsOn hr (hX.mul hm) hq he) (wall_dependsOn hr hm hp he)

theorem local_image (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) (y : Noise I) :
    DependsOn (fun σ => image (prior β r σ) S y F) (cubeWall r : Set Site) := by
  intro σ τ he
  apply Measure.ext
  intro s hm
  let g : E → ℝ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hm
  have hh (ω : SpinConfiguration 2) : image (prior β r ω) S y F s =
      ENNReal.ofReal (posterior (prior β r ω) S y (g ∘ F)) := by
    have := image_probability (prior β r ω) hS y hF
    rw [← ofReal_measureReal (measure_ne_top (image (prior β r ω) S y F) s),
      ← integral_indicator_one hm, posterior_eq_integral _ hS]
    exact congrArg ENNReal.ofReal (integral_map_of_stronglyMeasurable
      (μ := post (prior β r ω) S y) hF hg.stronglyMeasurable)
  rw [hh,hh]
  exact congrArg ENNReal.ofReal (local_posterior hr hS hs (hg.comp hF)
    (fun _ _ hw => congrArg g (hf hw)) y he)

theorem wall_copy_image (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) (y : Noise I) (σ : SpinConfiguration 2) :
    image (prior β r (copyWall r (LayerBridge.Exterior.read (cubeWall r) σ))) S y F = image (prior β r σ) S y F := by
  apply local_image hr hS hs hF hf y
  intro i hi
  rw [copyWall,fillRegion,dite_eq_left (show i ∈ cubeWall r from hi)]
  rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation
end
