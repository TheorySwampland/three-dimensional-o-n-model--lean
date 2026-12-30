module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Distance

/-! A family of rows and the wall of its reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Height Stress.Fixed.Construction.Mesh.Height.Variation

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I E : Type} [Fintype I] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {ν : Grid.Law} {r : ℕ}
    {S : I × Fin 2 → Observable} {F : SpinConfiguration 2 → E}
    {f : State I r → SpinConfiguration 2 → ℝ}

theorem wall_compare (hν : Row β ν)
    (hS : ∀ u, Measurable (S u)) (hf : Gap.Report.Test (Function.uncurry f) 1)
    {A : Finset Site} (ha : ∀ p, DependsOn (f p) (A : Set Site)) :
    (∫ p, conditional β r S f p - unconditional r ν S f p
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ Endpoint.tv ν S A (cubeWall r) := by
  let g (y : Noise I) (σ : SpinConfiguration 2) := pairTest f y σ σ
  have hg : Gap.Report.Test (Function.uncurry g) 1 :=
    hf.comp ((measurable_fst.prodMk
      ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_snd)).prodMk measurable_snd)
  have hh := expect_test ν hS hf
  have he : (∫ p, conditional β r S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ σ, g (output S p) σ ∂post ν S (output S p) ∂ν.toMeasure.prod (Grid.noise I) :=
    (conditional_identity hν hS hf).trans (average ν hS hg)
  have hu : (∫ p, unconditional r ν S f p ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ τ, expect ν S f (output S p) τ ∂post ν S (output S p)
        ∂ν.toMeasure.prod (Grid.noise I) := average ν hS hh
  have hi := integrated_post ν hS hg
  have hj := integrated_post ν hS hh
  rw [integral_sub ((conditional_test hS hf).integrable _)
    ((unconditional_test ν hS hf).integrable _),he,hu,← integral_sub hi hj]
  exact integral_mono (hi.sub hj) ((Endpoint.gap_kernel (Endpoint.base ν hS) A
    (cubeWall r)).integrable _) fun p => wall_gap ν hS hf ha (output S p)

theorem boundary_projected (hν : Row β ν) (hr : 0 < r)
    (hS : ∀ u, Measurable (S u)) (hs : ∀ u, DependsOn (S u) (box r : Set Site))
    (hF : Measurable F) (hx : DependsOn F (box r : Set Site))
    {A : Finset Site} (ha : DependsOn F (A : Set Site)) :
    (∫ p, tvDist (image ν S (output S p) F)
      (image (prior β r p.1) S (output S p) F) ∂ν.toMeasure.prod (Grid.noise I)) ≤
        Endpoint.tv ν S A (cubeWall r) := by
  obtain ⟨g,hg,hd,he⟩ := wall_witness ν hr hS hs hF hx ha
  refine Eq.trans_le (integral_congr_ae ?_) (wall_compare hν hS hg hd)
  exact Filter.Eventually.of_forall fun p => he (output S p) p.1

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Chain.Table

variable {I J : Type} [Fintype I] [Fintype J] {ν : Grid.Law} {r : ℕ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : J × Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}

theorem boundary_le (hν : Row β ν) (hr : 0 < r)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (i : I) (b : Axis)
    (hv : ∀ c, DependsOn (V i b c) (box r : Set Site)) {A : Finset Site}
    (ha : ∀ c, DependsOn (S (i,c)) (A : Set Site))
    (ht : ∀ c, DependsOn (V i b c) (A : Set Site)) :
    Chain.Table.boundaryDistance β ν r S V i b ≤ Endpoint.tv ν S A (cubeWall r) := by
  let κ := baseRecords ν hS hV i b
  let η := Posterior.boundaryRecords β (box (r-1)) hS hV i b
  have hm := measurable_record hS hV i b
  have : IsMarkovKernel κ := ⟨fun p => image_probability ν hS (output S p) hm⟩
  have : IsMarkovKernel η := ⟨fun p => image_probability (prior β r p.1) hS (output S p) hm⟩
  have hu := Gap.Report.variation_test κ η
  refine (integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg)
    (hu.integrable (ν.toMeasure.prod (Grid.noise I))) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun p =>
      score_le ν (prior β r p.1) hS hV hS hV i i b p p (fun _ => rfl)
  · exact boundary_projected hν hr hS hs hm
      (Endpoint.record_depends (fun c => hs (i,c)) hv) (Endpoint.record_depends ha ht)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Height.Variation
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior Height.Distance Height.Endpoint
open Scaling.Thermal.Detect.Mesh.Chain.Table (boundaryDistance)

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample)
    (k : Nets.Label) (a : Bool)

theorem family_boundary (hν : Row β ν) (hr : 1 ≤ r)
    (S : Finset Nets.Label) (x : Profile) (i : ↥S) (b : Axis) {A : Finset Site}
    (ha : N.footprint r ω i ⊆ A) :
    let X := N.family W ν r ω k a S
    Chain.Table.boundaryDistance β ν r (X.signal x) (X.velocity x) i b ≤ tv ν (X.signal x) A (cubeWall r) := by
  intro X
  have hi := N.family_support W ν r ω k a S i x
  refine Height.Variation.boundary_le hν hr (X.signal_measurable x)
    (X.velocity_measurable x) ?_ i b ?_ ?_ ?_
  · rintro ⟨j,c⟩ σ τ he
    exact (N.family_support W ν r ω k a S j x).1 c fun z hz =>
      he z (N.mem_footprint.mp hz).1
  · exact fun c _ _ he => hi.2 b c fun z hz => he z (N.mem_footprint.mp hz).1
  · exact fun c _ _ he => hi.1 c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hi.2 b c fun z hz => he z (ha hz)

variable (β) in
def rowDistance (x : Profile) : ↥(N.patch ω k) → Axis → ℝ :=
  Height.Distance.distance β ν r (N.insertEquiv ω k)
    (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k)) x

theorem row_wall (hν : Row β ν) (hr : 1 ≤ r)
    (x : Profile) (j : ↥(N.patch ω k)) (b : Axis) {A : Finset Site}
    (ha : N.footprint r ω j ⊆ A) :
    (Nets.rowDistance β N) W ν r ω k a x j b ≤
      tv ν ((N.family W ν r ω k a (insert k (N.patch ω k))).signal x) A (cubeWall r) +
      tv ν ((N.family W ν r ω k a (N.patch ω k)).signal x) A (cubeWall r) := by
  have hu := (Nets.family_boundary N) W ν r ω k a hν hr (insert k (N.patch ω k)) x
    (N.insertEquiv ω k (some j)) b ha
  have hv := (Nets.family_boundary N) W ν r ω k a hν hr (N.patch ω k) x j b ha
  exact (min_le_right _ _).trans (add_le_add hu hv)

theorem row_erase (x : Profile) (j : ↥(N.patch ω k)) (b : Axis) {A B : Finset Site}
    (ha : N.footprint r ω j ⊆ A) (hb : N.footprint r ω k ⊆ B) :
    (Nets.rowDistance β N) W ν r ω k a x j b ≤
      tv ν ((N.family W ν r ω k a (N.patch ω k)).signal x) A B := by
  let X := N.family W ν r ω k a (insert k (N.patch ω k))
  let Y := N.family W ν r ω k a (N.patch ω k)
  have hj := N.family_support W ν r ω k a (N.patch ω k) j x
  have hk := N.family_support W ν r ω k a (insert k (N.patch ω k)) (N.insertEquiv ω k none) x
  refine (min_le_left _ _).trans (Height.Variation.erase_le ν (N.insertEquiv ω k)
    (X.signal_measurable x) (X.velocity_measurable x) (Y.signal_measurable x)
    (Y.velocity_measurable x) (fun _ _ => rfl) j b (fun _ => rfl) ?_ ?_ ?_)
  · exact fun c _ _ he => hj.1 c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hj.2 b c fun z hz => he z (ha hz)
  · exact fun c _ _ he => hk.1 c fun z hz => he z (hb hz)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
