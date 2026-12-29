module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.PatternLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-! The candidate likelihood ratio for redrawing S from the angular
record J, while observing all angles on the disjoint set A. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Equator.Prior.Volume (haar integrable)
open scoped Topology

variable {S J T A B : Finset Site} {X Y Z R : Reading} {ε : ℝ}

open Stress.Fixed (IsBoundedObservable)

def ratio (J S A : Finset Site) (σ : Spin) :=
  density (J ∪ S) σ / density J σ * density A σ / density (A ∪ S) σ

theorem ratio_pos (J S A : Finset Site) (σ : Spin) : 0 < ratio J S A σ :=
  div_pos (mul_pos (div_pos (positive _ _) (positive _ _)) (positive _ _)) (positive _ _)

theorem ratio_continuous (J S A : Finset Site) : Continuous (ratio J S A) :=
  (((continuous _).div (continuous _) (fun σ => (positive _ σ).ne')).mul (continuous _)).div
    (continuous _) (fun σ => (positive _ σ).ne')

theorem ratio_self (J S : Finset Site) : ratio J S J = 1 := by
  funext σ
  rw [ratio,div_mul_cancel₀ _ (positive _ _).ne',div_self (positive _ _).ne']
  rfl

theorem ratio_depends (hj : J ⊆ A) : DependsOn (ratio J S A) ((A ∪ S : Finset Site) : Set Site) := by
  intro σ τ he
  have h₁ : (A : Set Site) ⊆ (A ∪ S : Finset Site) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  have h₂ : ((J ∪ S : Finset Site) : Set Site) ⊆ (A ∪ S : Finset Site) :=
    Finset.coe_subset.mpr (Finset.union_subset_union hj (Finset.Subset.refl S))
  rw [ratio,ratio,((local_density A).mono h₁ he),((local_density _).mono h₂ he),
    ((local_density J).mono ((Finset.coe_subset.mpr hj).trans h₁) he),local_density _ he]

def weight (J S : Finset Site) (Y : Reading) (σ : Spin) :=
  density (J ∪ S) σ / density J σ * Y σ

theorem weight_depends (J : Finset Site) (hd : DependsOn Y (S : Set Site)) :
    DependsOn (weight J S Y) ((J ∪ S : Finset Site) : Set Site) := by
  intro σ τ h
  rw [weight,weight,local_density _ h,
    (local_density J).mono (Finset.coe_subset.mpr Finset.subset_union_left) h,
    hd.mono (Finset.coe_subset.mpr Finset.subset_union_right) h]

theorem weight_bound (J S : Finset Site) (hy : Valid Y) : IsBoundedObservable (weight J S Y) :=
  (IsBoundedObservable.of_continuous
    ((continuous _).div (continuous _) (fun σ => (positive _ σ).ne'))).mul ⟨hy.1,1,hy.abs⟩

theorem mean_bound (J : Finset Site) (hx : IsBoundedObservable X) :
    IsBoundedObservable (Equator.Prior.Volume.mean J X) := by
  obtain ⟨hm,C,hc⟩ := hx
  have h : Measurable (fun z : Spin × Spin => X (Equator.Prior.Volume.blend J z.1 z.2)) :=
    hm.comp (Equator.Prior.Volume.continuous_blend J).measurable
  refine ⟨h.stronglyMeasurable.integral_prod_right'.measurable,C,fun σ => ?_⟩
  simp only [Equator.Prior.Volume.mean,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one,one_mul] using norm_integral_le_of_norm_le_const
    (μ := haar) (f := fun τ => X (Equator.Prior.Volume.blend J σ τ)) (C := C)
    (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (hc _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
