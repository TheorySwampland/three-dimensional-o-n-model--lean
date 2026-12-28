module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Region
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Pinned angles around the trial region determine its conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

private theorem mass_product (hη : InRegion betaChi U η) (ht : T ⊆ U)
    (hu : neighborhood T ⊆ U) (X : ℝ) (p q : Sample)
    (hop : ∀ i ∈ neighborhood T \ T, q.1.1 i = p.1.1 i)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ)
    (hg : Continuous g) (ho : ∀ σ τ, (∀ x ∉ T, σ x = τ x) → g σ = g τ) :
    Magnetic.mass η X U (U \ T) ∅ ∅ q (fun σ => f σ * g σ) =
      (∫ σ, f σ ∂(updateLaw betaChi T p.1.1).toMeasure) *
      Magnetic.mass η X U (U \ T) ∅ ∅ q g := by
  have hg' := update_outside q.1.1 (continuous_const (y := (1 : ℝ))) hg ho
  simp only [one_mul,integral_const,probReal_univ,one_smul] at hg'
  rw [mass_fixed (f := fun σ => f σ * g σ) hη ht hu X q (hf.mul hg),mass_fixed hη ht hu X q hg,
    update_outside q.1.1 hf hg ho,update_inside q.1.1 p.1.1 hop hf hs,hg']
  ring

/-- Conditioned on a complete surrounding ring, an interior
measurement has the update-law mean even in the presence of a test
of all remaining exterior spins. -/
theorem plain_product (hη : InRegion betaChi U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Sample)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ)
    (hg : Continuous g) (ho : ∀ σ τ, (∀ x ∉ T, σ x = τ x) → g σ = g τ) :
    (∫ σ, f σ * g σ ∂(Magnetic.state η X U L ∅ ∅ p).toMeasure) =
      (∫ σ, f σ ∂(updateLaw betaChi T p.1.1).toMeasure) *
      ∫ σ, g σ ∂(Magnetic.state η X U L ∅ ∅ p).toMeasure := by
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
  apply mul_left_cancel₀ (Magnetic.density_pos η X U L ∅ ∅ p).ne'
  rw [mul_left_comm (Magnetic.density ..) (∫ σ, f σ ∂(updateLaw betaChi T p.1.1).toMeasure),
    ← Magnetic.mass_average η X U L ∅ ∅ p hfg.measurable,
    ← Magnetic.mass_average η X U L ∅ ∅ p hg.measurable,
    Magnetic.mass_split η X U L ∅ ∅ p hv hfg,Magnetic.mass_split η X U L ∅ ∅ p hv hg,
    ← integral_const_mul,he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hop : ∀ i ∈ neighborhood T \ T, (fill V (p,z)).1.1 i = p.1.1 i := by
    intro i hi
    have h : i ∉ V := fun h' => (mem_sdiff.mp (hv h')).2 (hn hi)
    simp [fill,White.fill,fillRegion,h]
  exact mass_product hη (ht.trans sdiff_subset) hu X p _ hop hf hs hg ho

theorem plain_mean (hη : InRegion betaChi U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Sample)
    (hf : Continuous f) (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    (∫ σ, f σ ∂(Magnetic.state η X U L ∅ ∅ p).toMeasure) =
      ∫ σ, f σ ∂(updateLaw betaChi T p.1.1).toMeasure := by
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    plain_product hη hL ht hn X p hf hs (continuous_const (y := (1 : ℝ))) (by intros; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
