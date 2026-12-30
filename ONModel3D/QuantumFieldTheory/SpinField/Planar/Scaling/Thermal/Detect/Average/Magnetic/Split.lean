module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
import Mathlib.Tactic.Ring

/-! Disintegrating the posterior when new angles are pinned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open LayerBridge.Exterior (read continuous_read)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

variable (β) in
/-- Unnormalized posterior test integral with the true angles in J pinned. -/
def mass (f : Channel.Field → ℝ) : ℝ :=
  Directional.prior (U \ J) p.1.1
    (fun σ => weight β ν X U D A ((σ,p.1.2),p.2) * f σ)

theorem mass_one : mass β ν X U J D A p (fun _ => 1) = density β ν X U J D A p := by
  simp only [mass,Directional.prior,mul_one]
  rfl

theorem mass_average {f : Channel.Field → ℝ} (hf : Measurable f) :
    mass β ν X U J D A p f =
      density β ν X U J D A p * ∫ σ, f σ ∂(state β ν X U J D A p).toMeasure := by
  rw [state_average ν X U J D A p hf,mul_div_cancel₀ _ (density_pos ..).ne']
  rfl

theorem mass_split {P : Finset Site} (hP : P ⊆ U \ J)
    {f : Channel.Field → ℝ} (hf : Continuous f) :
    mass β ν X U J D A p f =
      ∫ e, mass β ν X U (J ∪ P) D A (fill P (p,e)) f ∂reference 2 P := by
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
    Continuous fun σ : Channel.Field => density β ν X U J D A ((σ,p.1.2),p.2) := by
  let g (σ : Channel.Field) (η : Pattern 2 (U \ J)) :=
    weight β ν X U D A ((fillRegion (U \ J) σ η,p.1.2),p.2)
  have hc : Continuous (Function.uncurry g) :=
    (continuous_weight_at ν X U D A p).comp (continuous_fillRegion (U \ J))
  have h : Continuous fun σ => ∫ η, g σ η ∂reference 2 (U \ J) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference 2 (U \ J)) hc isCompact_univ
  exact h

variable (β) in
def nextDensity (P : Finset Site) (e : Pattern 2 P) : ℝ :=
  density β ν X U (J ∪ P) D A (fill P (p,e)) / density β ν X U J D A p

theorem nextDensity_pos (P : Finset Site) (e : Pattern 2 P) :
    0 < nextDensity β ν X U J D A p P e :=
  div_pos (density_pos ..) (density_pos ..)

theorem nextDensity_continuous (P : Finset Site) :
    Continuous (nextDensity β ν X U J D A p P) :=
  ((continuous_density_at ν X U (J ∪ P) D A p).comp
    (continuous_fill P p.1.1)).div_const _

theorem nextDensity_mass {P : Finset Site} (hP : P ⊆ U \ J) :
    (∫ e, nextDensity β ν X U J D A p P e ∂reference 2 P) = 1 := by
  have h := mass_split (β := β) ν X U J D A p hP (continuous_const (y := (1 : ℝ)))
  simp only [mass_one] at h
  unfold nextDensity
  rw [integral_div,← h,div_self (density_pos ..).ne']

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem continuous_mass {f : Channel.Field → ℝ} (hf : Continuous f) :
    Continuous fun σ : Channel.Field => mass β ν X U J D A ((σ,p.1.2),p.2) f := by
  let g (σ : Channel.Field) (η : Pattern 2 (U \ J)) :=
    let τ := fillRegion (U \ J) σ η
    weight β ν X U D A ((τ,p.1.2),p.2) * f τ
  have hc : Continuous (Function.uncurry g) :=
    ((continuous_weight_at ν X U D A p).mul hf).comp (continuous_fillRegion (U \ J))
  have h : Continuous fun σ => ∫ η, g σ η ∂reference 2 (U \ J) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference 2 (U \ J)) hc isCompact_univ
  exact h

theorem continuous_state_mean {f : Channel.Field → ℝ} (hf : Continuous f) :
    Continuous fun σ : Channel.Field =>
      ∫ τ, f τ ∂(state β ν X U J D A ((σ,p.1.2),p.2)).toMeasure := by
  have h : Continuous fun σ : Channel.Field => mass β ν X U J D A ((σ,p.1.2),p.2) f /
      density β ν X U J D A ((σ,p.1.2),p.2) :=
    (continuous_mass ν X U J D A p hf).div (continuous_density_at ν X U J D A p)
    (fun _ => (density_pos ..).ne')
  simp only [mass_average ν X U J D A _ hf.measurable,
    mul_div_cancel_left₀ _ (density_pos ..).ne'] at h
  exact h

theorem continuous_prediction (Z : Finset Site) (j : Tag) (i : Fin 2) :
    Continuous fun z : Pattern 2 Z => prediction β ν X U (J ∪ Z) D A (fill Z (p,z)) j i :=
  (continuous_state_mean ν X U (J ∪ Z) D A p
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))).comp
      (continuous_fill Z p.1.1)

theorem continuous_nextDensity (Z Q : Finset Site) :
    Continuous (Function.uncurry fun z : Pattern 2 Z =>
      nextDensity β ν X U (J ∪ Z) D A (fill Z (p,z)) Q) := by
  have h₁ : Continuous fun t : Pattern 2 Z × Pattern 2 Q =>
      fillRegion Q (fillRegion Z p.1.1 t.1) t.2 :=
    (continuous_fillRegion Q).comp
      (((continuous_fill Z p.1.1).comp continuous_fst).prodMk continuous_snd)
  have h₂ := ((continuous_density_at (β := β) ν X U (J ∪ Z) D A p).comp
    (continuous_fill Z p.1.1)).comp (continuous_fst (Y := Pattern 2 Q))
  exact ((continuous_density_at ν X U (J ∪ Z ∪ Q) D A p).comp h₁).div h₂
    (fun _ => (density_pos ..).ne')

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open Substitute (delta divergence bitCost)

theorem angleCost_eq (ν : Channel.State) (X : ℝ) {U J P Q : Finset Site}
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) (hQ : Q ⊆ U \ (J ∪ P)) :
    let f := nextDensity β ν X U (J ∪ P) D A p Q
    let g := nextDensity β ν X U J D A p Q
    (∫ e, Real.log (f e / g e) * f e ∂reference 2 Q) = Substitute.divergence (reference 2 Q) f g := by
  intro f g
  have h₁ : Continuous f := nextDensity_continuous ..
  have h₂ : Continuous g := nextDensity_continuous ..
  have hf : ∀ x, 0 < f x := fun _ => nextDensity_pos ..
  have hg : ∀ x, 0 < g x := fun _ => nextDensity_pos ..
  have hm := ((h₁.div h₂ fun x => (hg x).ne').log fun x => (div_pos (hf x) (hg x)).ne').mul h₁
  exact divergence_eq hf hg (hm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (nextDensity_mass ν X U (J ∪ P) D A p hQ)
    (nextDensity_mass ν X U J D A p (hQ.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
