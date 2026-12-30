module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Factor a fully surrounded spin region out of an ambient density, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

theorem update_density (T : Finset Site) (σ : Channel.Field) (hf : Continuous f) :
    (∫ τ, f τ ∂(updateLaw β T σ).toMeasure) =
      ∫ z, f (fillRegion T σ z) * conditionalDensity β T σ z ∂reference 2 T := by
  have he := integral_updateLaw β T σ (⟨f,hf⟩ : C(Channel.Field,ℝ))
  change (∫ τ, f τ ∂(updateLaw β T σ).toMeasure) = _ at he
  rw [he]
  simp only [resample,finiteExpectation,conditionalDensity,← mul_div_assoc,integral_div]
  rfl

private theorem actual_fill (hη : LayerBridge.Surface.InRegion β U η) (ht : T ⊆ U)
    (hn : neighborhood T ⊆ U) (σ : Channel.Field) (z : Pattern 2 T) :
    actual β η U (fillRegion T σ z) =
      actual β η (U \ T) σ * conditionalDensity β T σ z := by
  have hd : neighborhood (U \ (U \ T)) ⊆ U := by rwa [Finset.sdiff_sdiff_eq_self ht]
  have he : LayerBridge.Exterior.read (U \ T) (fillRegion T σ z) = LayerBridge.Exterior.read (U \ T) σ := by
    funext i
    simp [LayerBridge.Exterior.read,fillRegion,(mem_sdiff.mp i.property).2]
  rw [Shell.factor hη (Subset.refl U) sdiff_subset hd,Finset.sdiff_sdiff_eq_self ht,
    Displacement.Report.Layer.density_fill]
  simp only [actual,he]

theorem mass_fixed (hη : LayerBridge.Surface.InRegion β U η) (ht : T ⊆ U)
    (hn : neighborhood T ⊆ U) (X : ℝ) (q : Magnetic.Sample) (hf : Continuous f) :
    Magnetic.mass β η X U (U \ T) ∅ ∅ q f = actual β η (U \ T) q.1.1 *
      ∫ σ, f σ ∂(updateLaw β T q.1.1).toMeasure := by
  rw [Magnetic.mass,Finset.sdiff_sdiff_eq_self ht,Directional.prior,update_density T q.1.1 hf,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [Magnetic.weight,White.weight,Magnetic.factor,sum_empty,prod_empty,
      Real.exp_zero,mul_one,actual_fill hη ht hn]
    ring)

theorem update_on (σ τ : Channel.Field) (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (z : Pattern 2 T) : conditionalDensity β T σ z = conditionalDensity β T τ z := by
  have he : ∀ i ∈ neighborhood T, fillRegion T σ z i = fillRegion T τ z i := by
    intro i hi
    by_cases hx : i ∈ T
    · simp [fillRegion,hx]
    simp [fillRegion,hx,h i (mem_sdiff.mpr ⟨hi,hx⟩)]
  have hw := funext (PhaseDiagram.weight_eq_of_neighborhood he β)
  rw [← Displacement.Report.Layer.density_fill, ← Displacement.Report.Layer.density_fill]
  simp only [Displacement.Report.Layer.density,Layer.fill_read,conditionalDensity,hw]

theorem update_inside (σ τ : Channel.Field) (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (hf : Continuous f) (hs : ∀ ξ ζ, (∀ i ∈ T, ξ i = ζ i) → f ξ = f ζ) :
    (∫ ξ, f ξ ∂(updateLaw β T σ).toMeasure) =
      ∫ ξ, f ξ ∂(updateLaw β T τ).toMeasure := by
  rw [update_density T σ hf,update_density T τ hf]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [update_on σ τ h,hs (fillRegion T σ z) (fillRegion T τ z)
    (fun i hi => by simp [fillRegion,hi])]

theorem update_outside (σ : Channel.Field)
    (hf : Continuous f) (hg : Continuous g) (ho : ∀ ξ ζ, (∀ i ∉ T, ξ i = ζ i) → g ξ = g ζ) :
    (∫ ξ, f ξ * g ξ ∂(updateLaw β T σ).toMeasure) =
      (∫ ξ, f ξ ∂(updateLaw β T σ).toMeasure) * g σ := by
  rw [update_density (f := fun ξ => f ξ * g ξ) T σ (hf.mul hg),update_density T σ hf,← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [ho (fillRegion T σ z) σ (fun i hi => by simp [fillRegion,hi])]
  ring

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

private theorem mass_product (hη : LayerBridge.Surface.InRegion β U η) (ht : T ⊆ U)
    (hu : neighborhood T ⊆ U) (X : ℝ) (p q : Magnetic.Sample)
    (hop : ∀ i ∈ neighborhood T \ T, q.1.1 i = p.1.1 i)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ)
    (hg : Continuous g) (ho : ∀ σ τ, (∀ x ∉ T, σ x = τ x) → g σ = g τ) :
    Magnetic.mass β η X U (U \ T) ∅ ∅ q (fun σ => f σ * g σ) =
      (∫ σ, f σ ∂(updateLaw β T p.1.1).toMeasure) *
      Magnetic.mass β η X U (U \ T) ∅ ∅ q g := by
  have hg' := update_outside (β := β) q.1.1 (continuous_const (y := (1 : ℝ))) hg ho
  simp only [one_mul,integral_const,probReal_univ,one_smul] at hg'
  rw [mass_fixed (f := fun σ => f σ * g σ) hη ht hu X q (hf.mul hg),mass_fixed hη ht hu X q hg,
    update_outside q.1.1 hf hg ho,update_inside q.1.1 p.1.1 hop hf hs,hg']
  ring

/-- Conditioned on a complete surrounding ring, an interior
measurement has the update-law mean even in the presence of a test
of all remaining exterior spins. -/
theorem plain_product (hη : LayerBridge.Surface.InRegion β U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Magnetic.Sample)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ)
    (hg : Continuous g) (ho : ∀ σ τ, (∀ x ∉ T, σ x = τ x) → g σ = g τ) :
    (∫ σ, f σ * g σ ∂(Magnetic.state β η X U L ∅ ∅ p).toMeasure) =
      (∫ σ, f σ ∂(updateLaw β T p.1.1).toMeasure) *
      ∫ σ, g σ ∂(Magnetic.state β η X U L ∅ ∅ p).toMeasure := by
  let V := (U \ L) \ T
  have hv : V ⊆ U \ L := sdiff_subset
  have hu : neighborhood T ⊆ U := by
    intro i hi
    by_cases hx : i ∈ T
    · exact (mem_sdiff.mp (ht hx)).1
    exact hL (hn (mem_sdiff.mpr ⟨hi,hx⟩))
  have he : L ∪ V = U \ T := by
    ext i
    have h : i ∈ L → i ∈ U := fun hi => hL hi
    have h' : i ∈ T → i ∉ L := fun hi => (mem_sdiff.mp (ht hi)).2
    simp only [V,mem_union,mem_sdiff]
    tauto
  have hfg : Continuous (fun σ => f σ * g σ) := hf.mul hg
  apply mul_left_cancel₀ (Magnetic.density_pos (β := β) η X U L ∅ ∅ p).ne'
  rw [mul_left_comm (Magnetic.density β η X U L ∅ ∅ p) (∫ σ, f σ ∂(updateLaw β T p.1.1).toMeasure),
    ← Magnetic.mass_average η X U L ∅ ∅ p hfg.measurable,
    ← Magnetic.mass_average η X U L ∅ ∅ p hg.measurable,
    Magnetic.mass_split η X U L ∅ ∅ p hv hfg,Magnetic.mass_split η X U L ∅ ∅ p hv hg,
    ← integral_const_mul,he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hop : ∀ i ∈ neighborhood T \ T, (Magnetic.fill V (p,z)).1.1 i = p.1.1 i := by
    intro i hi
    have h : i ∉ V := fun h' => (mem_sdiff.mp (hv h')).2 (hn hi)
    simp [Magnetic.fill,White.fill,fillRegion,h]
  exact mass_product hη (ht.trans sdiff_subset) hu X p _ hop hf hs hg ho

theorem plain_mean (hη : LayerBridge.Surface.InRegion β U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Magnetic.Sample)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    (∫ σ, f σ ∂(Magnetic.state β η X U L ∅ ∅ p).toMeasure) =
      ∫ σ, f σ ∂(updateLaw β T p.1.1).toMeasure := by
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    plain_product hη hL ht hn X p hf hs (continuous_const (y := (1 : ℝ))) (by intros; rfl)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
