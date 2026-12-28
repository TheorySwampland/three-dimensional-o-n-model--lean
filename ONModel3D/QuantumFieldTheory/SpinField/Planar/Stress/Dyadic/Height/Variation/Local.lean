module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Information.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! # Locality of the posterior at a real exterior boundary

When the table and the tested statistic use only spins in the observed
box, every posterior integral with the updated prior depends on the
old spins only through its outer wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {I E : Type} [Fintype I] [MeasurableSpace E] {r : ℕ}
    {S : I × Fin 2 → Observable} {X : Observable} {F : SpinConfiguration 2 → E}

def prior (r : ℕ) (σ : SpinConfiguration 2) : Grid.Law :=
  updateLaw betaChi (box (r-1)) σ

theorem local_posterior (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hX : Measurable X)
    (hx : DependsOn X (box r : Set Site)) (y : Noise I) :
    DependsOn (fun σ => posterior (prior r σ) S y X) (cubeWall r : Set Site) := by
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
    DependsOn (fun σ => image (prior r σ) S y F) (cubeWall r : Set Site) := by
  intro σ τ he
  apply Measure.ext
  intro s hm
  let g : E → ℝ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hm
  have hh (ω : SpinConfiguration 2) : image (prior r ω) S y F s =
      ENNReal.ofReal (posterior (prior r ω) S y (g ∘ F)) := by
    have := image_probability (prior r ω) hS y hF
    rw [← ofReal_measureReal (measure_ne_top (image (prior r ω) S y F) s),
      ← integral_indicator_one hm, posterior_eq_integral _ hS]
    exact congrArg ENNReal.ofReal (integral_map_of_stronglyMeasurable
      (μ := post (prior r ω) S y) hF hg.stronglyMeasurable)
  rw [hh,hh]
  exact congrArg ENNReal.ofReal (local_posterior hr hS hs (hg.comp hF)
    (fun _ _ hw => congrArg g (hf hw)) y he)

def copyWall (r : ℕ) (z : Pattern 2 (cubeWall r)) : SpinConfiguration 2 :=
  fillRegion (cubeWall r) (fun _ => ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩) z

theorem measurable_copyWall (r : ℕ) : Measurable (copyWall r) :=
  (continuous_fill (cubeWall r) _).measurable

theorem wall_copy_image (hr : 0 < r) (hS : ∀ u, Measurable (S u))
    (hs : ∀ u, DependsOn (S u) (box r : Set Site)) (hF : Measurable F)
    (hf : DependsOn F (box r : Set Site)) (y : Noise I) (σ : SpinConfiguration 2) :
    image (prior r (copyWall r (read (cubeWall r) σ))) S y F = image (prior r σ) S y F := by
  apply local_image hr hS hs hF hf y
  intro i hi
  rw [copyWall,fillRegion,dite_eq_left (show i ∈ cubeWall r from hi)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
