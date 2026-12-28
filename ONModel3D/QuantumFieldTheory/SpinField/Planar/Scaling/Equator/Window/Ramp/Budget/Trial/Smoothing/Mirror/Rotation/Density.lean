module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Region
import ONModel3D.StatisticalMechanics.LayerChain.Marginal

/-! A continuous weighted density on one set of pinned angles.
The weight may read all sites outside the updated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open LayerBridge.Surface
open LayerBridge.Exterior (updates_kernel)
open Stress.Fixed.Construction.WallGate (region mem_region region_disjoint induced sample
  continuous_sample sample_depends average_induced)
open NonGaussian (betaChi)
open Quarter (observe_depends)
open Relay

variable {S T D E Λ : Finset Site} {F : SpinConfiguration 2 → ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}

def table (h : S ⊆ Λ) (z : ↥Λ → Circle) : Pattern 2 S :=
  Finset.restrict₂ (π := fun _ => Spin 2) h ((XY.points ↥Λ).symm z)

def likelihood (D S : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 S) : ℝ :=
  windowDensity 2 S (betaChi, updateLaw betaChi D σ) y

theorem continuous_likelihood (D S : Finset Site) :
    Continuous (likelihood D S).uncurry :=
  Continuous.eval (((windowDensity 2 S).continuous.comp
      (continuous_const.prodMk ((continuous_updateLaw 2 betaChi D).comp continuous_fst))))
    continuous_snd

def weighted (μ : ProbabilityMeasure (SpinConfiguration 2)) (D S : Finset Site)
    (F : SpinConfiguration 2 → ℝ) (y : Pattern 2 S) :=
  ∫ σ, likelihood D S σ y * F σ ∂μ.toMeasure

theorem continuous_weighted (hF : Continuous F) : Continuous (weighted μ D S F) := by
  have h : Continuous (fun p : Pattern 2 S × SpinConfiguration 2 =>
      likelihood D S p.2 p.1 * F p.2) :=
    ((continuous_likelihood D S).comp continuous_swap).mul (hF.comp continuous_snd)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := μ.toMeasure) h isCompact_univ

theorem test (hu : Updates betaChi D μ) (hs : S ⊆ D)
    (hF : Continuous F) (hd : DependsOn F (D : Set Site)ᶜ) (G : C(Pattern 2 S, ℝ)) :
    (∫ σ, observe G σ * F σ ∂μ.toMeasure) =
      ∫ y, G y * weighted μ D S F y ∂reference 2 S := by
  let k (σ : SpinConfiguration 2) (y : Pattern 2 S) :=
    G y * likelihood D S σ y * F σ
  have hk : Continuous k.uncurry :=
    ((G.continuous.comp continuous_snd).mul (continuous_likelihood D S)).mul
      (hF.comp continuous_fst)
  rw [hu.integral (F := fun σ => observe G σ * F σ) (((observe G).continuous.mul hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  calc
    _ = ∫ σ, ∫ y, k σ y ∂reference 2 S ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards with σ
      rw [Substitute.update_outside σ (observe G).continuous hF (fun _ _ h => hd h),
        integral_windowDensity (updates_kernel betaChi hs σ).window, ← integral_mul_const]
      rfl
    _ = ∫ y, ∫ σ, k σ y ∂μ.toMeasure ∂reference 2 S :=
      integral_integral_swap (hk.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := by simp only [k, weighted, mul_assoc, integral_const_mul]

theorem identify (hu : Updates betaChi D μ) (hs : S ⊆ D) (h : S ⊆ Λ)
    (hF : Continuous F) (hd : DependsOn F (D : Set Site)ᶜ)
    {f : (↥Λ → Circle) → ℝ} (hf : Continuous f)
    (hl : ∀ z w, (∀ i ∈ region Λ S, z i = w i) → f z = f w)
    (he : ∀ G : C(Pattern 2 S, ℝ), (∫ z, sample Λ (observe G) z * f z ∂XY.product ↥Λ) =
      ∫ σ, observe G σ * F σ ∂μ.toMeasure) (a : ↥Λ → Circle) :
    f a = weighted μ D S F (table h a) := by
  let embed (y : Pattern 2 S) (i : ↥Λ) := if m : i.val ∈ S then y ⟨i.val,m⟩ else XY.axis
  have hembed : Continuous embed := by
    refine continuous_pi fun i => ?_
    by_cases m : i.val ∈ S
    · simp only [embed, dite_eq_left m]
      exact continuous_apply _
    · simp only [embed, dite_eq_right m]
      exact continuous_const
  let g (y : Pattern 2 S) := f (XY.points ↥Λ (embed y))
  have hg : Continuous g := hf.comp ((XY.points ↥Λ).continuous.comp hembed)
  have ha (η : Pattern 2 Λ) : g (Finset.restrict₂ (π := fun _ => Spin 2) h η) =
      f (XY.points ↥Λ η) := by
    refine hl _ _ fun i hi => congrArg XY.point ?_
    exact dite_eq_left (mem_region.mp hi)
  have : (reference 2 S).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure fun _ : ↥S => sphereLaw 2
  have ht : g = weighted μ D S F := by
    refine LayerChain.eq_of_density_tests (reference 2 S) hg (continuous_weighted hF) fun G => ?_
    rw [← test hu hs hF hd G, ← he G,
      ← XY.integral_restrict_reference h (F := fun y => G y * g y) (G.continuous.mul hg),
      ← (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding]
    exact integral_congr_ae (.of_forall fun η => by simp only [Quarter.sample_observe h, ha])
  rw [← ht, table, ha, Homeomorph.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
