module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Posterior
public import ONModel3D.StatisticalMechanics.Directional.Split

/-! # Splitting the hidden sphere integral at an additional true window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

/-- Unnormalized posterior test integral with the true angles in J pinned. -/
def mass (f : Channel.Field → ℝ) : ℝ :=
  Directional.prior (U \ J) p.1.1
    (fun σ => weight ν X U D A ((σ,p.1.2),p.2) * f σ)

theorem mass_one : mass ν X U J D A p (fun _ => 1) = density ν X U J D A p := by
  simp only [mass,Directional.prior,mul_one]
  rfl

theorem mass_average {f : Channel.Field → ℝ} (hf : Measurable f) :
    mass ν X U J D A p f =
      density ν X U J D A p * ∫ σ, f σ ∂(state ν X U J D A p).toMeasure := by
  rw [state_average ν X U J D A p hf,mul_div_cancel₀ _ (density_pos ..).ne']
  rfl

theorem mass_split {P : Finset Site} (hP : P ⊆ U \ J)
    {f : Channel.Field → ℝ} (hf : Continuous f) :
    mass ν X U J D A p f =
      ∫ e, mass ν X U (J ∪ P) D A (fill P (p,e)) f ∂reference 2 P := by
  have hd : Disjoint P (U \ (J ∪ P)) := by
    exact disjoint_left.mpr fun i hi hx =>
      (mem_sdiff.mp hx).2 (mem_union_right J hi)
  have he : U \ J = P ∪ (U \ (J ∪ P)) := by
    ext i
    by_cases hi : i ∈ P
    · exact iff_of_true (hP hi) (mem_union_left _ hi)
    simp [hi]
  unfold mass
  conv_lhs => rw [he]
  exact Directional.prior_union hd p.1.1 ((continuous_weight_at ν X U D A p).mul hf)

theorem continuous_density_at :
    Continuous fun σ : Channel.Field => density ν X U J D A ((σ,p.1.2),p.2) := by
  let g (σ : Channel.Field) (η : Pattern 2 (U \ J)) :=
    weight ν X U D A ((fillRegion (U \ J) σ η,p.1.2),p.2)
  have hc : Continuous (Function.uncurry g) :=
    (continuous_weight_at ν X U D A p).comp (continuous_fillRegion (U \ J))
  have h : Continuous fun σ => ∫ η, g σ η ∂reference 2 (U \ J) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference 2 (U \ J)) hc isCompact_univ
  exact h

def nextDensity (P : Finset Site) (e : Pattern 2 P) : ℝ :=
  density ν X U (J ∪ P) D A (fill P (p,e)) / density ν X U J D A p

theorem nextDensity_pos (P : Finset Site) (e : Pattern 2 P) :
    0 < nextDensity ν X U J D A p P e :=
  div_pos (density_pos ..) (density_pos ..)

theorem nextDensity_continuous (P : Finset Site) :
    Continuous (nextDensity ν X U J D A p P) :=
  ((continuous_density_at ν X U (J ∪ P) D A p).comp
    (continuous_fill P p.1.1)).div_const _

theorem nextDensity_mass {P : Finset Site} (hP : P ⊆ U \ J) :
    (∫ e, nextDensity ν X U J D A p P e ∂reference 2 P) = 1 := by
  have h := mass_split ν X U J D A p hP (continuous_const (y := (1 : ℝ)))
  simp only [mass_one] at h
  unfold nextDensity
  rw [integral_div,← h,div_self (density_pos ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
