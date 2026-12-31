module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Charged
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Borel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Reflection

/-! Before iterating a screen, one annular pair already controls
a product in absolute mean. The two reference volumes may depend
on the graph on which this moment is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.LayerBridge Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap
open scoped Topology

variable {Ω : Finset Site} {a : Site → ℝ} {R : ℕ} {k : ℝ} {F G : Observable}

theorem Stack.product (h : Stack Ω a k R 0) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k) (hF : Continuous F) (hf : DependsOn F (↑(Ω ∩ box R) : Set Site))
    (hG : Continuous G) (hg : DependsOn G (↑(Ω \ box (512*R-1)) : Set Site)) :
    |Price.mean Ω a (F*G)| ≤ k*k *
      Price.mean (Ω ∩ box (8*R)) a (fun σ => |F σ|) *
      Price.mean (Ω \ box (8*R)) a (fun σ => |G σ|) := by
  have hg₀ := (annular_gate o hR ha hk h.inner h.outer (Finset.Subset.refl _) Finset.sdiff_subset)
  have hu := hg₀.pairing.bound _ _ (continuous_sample hF)
    ((show Pressure.Supported _ _ from sample_depends Finset.inter_subset_left hf).mono
      (region_mono Finset.inter_subset_right))
    (continuous_sample hG) (sample_depends Finset.sdiff_subset hg)
  have h₁ := hf.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  have h₂ := hg.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have h₃ : DependsOn (F*G) (Ω : Set Site) := fun _ _ he => congrArg₂ (· * ·) (h₁ he) (h₂ he)
  have h₄ : DependsOn (fun σ => |F σ|) (↑(Ω ∩ box (8*R)) : Set Site) := fun _ _ he =>
    congrArg abs ((hf.mono (Finset.coe_subset.mpr
      (Finset.inter_subset_inter (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))))) he)
  have h₅ : DependsOn (fun σ => |G σ|) (↑(Ω \ box (8*R)) : Set Site) := fun _ _ he =>
    congrArg abs ((hg.mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Critical.Cut.box_subset (by omega))))) he)
  rw [← average_graph o (Finset.Subset.refl _) a (hF.mul hG) h₃,
    ← average_graph o Finset.inter_subset_left a hF.abs h₄,
    ← average_graph o Finset.sdiff_subset a hG.abs h₅]
  exact hu

theorem Stack.absolute (h : Stack Ω a k R 0) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k)
    (hF : IsBoundedObservable F) (hf : DependsOn F (↑(Ω ∩ box R) : Set Site))
    (hG : IsBoundedObservable G) (hg : DependsOn G (↑(Ω \ box (512*R-1)) : Set Site)) :
    Price.mean Ω a (fun σ => |(F*G) σ|) ≤ k*k *
      Price.mean (Ω ∩ box (8*R)) a (fun σ => |F σ|) *
      Price.mean (Ω \ box (8*R)) a (fun σ => |G σ|) := by
  let D := Ω ∩ box (8*R)
  let E := Ω \ box (8*R)
  obtain ⟨U,hU⟩ := hF.2
  obtain ⟨V,hV⟩ := hG.2
  obtain ⟨f,hf₁,hf₂,hf₃,hf₄,hf₅⟩ := Pressure.approximate
    (Report.freeLaw Ω) (Report.freeLaw D) hF.1 hf hU
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄,hg₅⟩ := Pressure.approximate
    (Report.freeLaw Ω) (Report.freeLaw E) hG.1 hg hV
  have ht : Tendsto (fun i => Price.mean Ω a (fun σ => |f i σ| * |g i σ|)) atTop
      (𝓝 (Price.mean Ω a (fun σ => |(F*G) σ|))) := by
    refine limit_mean Ω a (C := U*V) (fun i => (hf₁ i).abs.mul (hg₁ i).abs) (fun i σ => ?_) ?_
    · rw [abs_mul,abs_abs,abs_abs]
      exact mul_le_mul (hf₃ i σ) (hg₃ i σ) (abs_nonneg _) ((abs_nonneg _).trans (hf₃ i σ))
    · filter_upwards [hf₄,hg₄] with σ h₁ h₂
      rw [Pi.mul_apply,abs_mul]
      exact h₁.abs.mul h₂.abs
  have hf' := limit_mean D a (F := fun σ => |F σ|) (f := fun i σ => |f i σ|)
    (fun i => (hf₁ i).abs) (fun i σ => (abs_abs _).le.trans (hf₃ i σ)) (hf₅.mono fun _ h => h.abs)
  have hg' := limit_mean E a (F := fun σ => |G σ|) (f := fun i σ => |g i σ|)
    (fun i => (hg₁ i).abs) (fun i σ => (abs_abs _).le.trans (hg₃ i σ)) (hg₅.mono fun _ h => h.abs)
  refine le_of_tendsto_of_tendsto ht ((hf'.const_mul (k*k)).mul hg') (.of_forall fun i => ?_)
  have hh := h.product o hR ha hk (hf₁ i).abs (fun _ _ e => congrArg abs (hf₂ i e))
    (hg₁ i).abs (fun _ _ e => congrArg abs (hg₂ i e))
  simp only [abs_abs] at hh
  exact (le_abs_self _).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
