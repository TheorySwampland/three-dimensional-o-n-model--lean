module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional information in the free cube

Inside the cube the entropy is submodular, the conditional information
is the mean of its density, and its negative part has mean at most one.
Away from the wall it is the information of the resampled windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open InformationTheory StatisticalMechanics PhaseDiagram UniqueCFT.Entropy
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Displacement.Report
open NonGaussian (betaChi)
open Plane (sample)

variable {n : ℕ} {S T J P Q : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem entropy_eq (h : S ⊆ box n) :
    entropy (sample n) S = -(cube n).expect fun σ => Real.log ((cube n).dens S σ) :=
  (cube_fits h).entropy

theorem entropy_gap (hs : S ⊆ box n) (ht : T ⊆ box n) :
    entropy (sample n) S + entropy (sample n) T - entropy (sample n) (S ∪ T) -
      entropy (sample n) (S ∩ T) = (cube n).expect ((cube n).info S T) := by
  have hl := (cube n).continuous_log
  rw [entropy_eq hs,entropy_eq ht,entropy_eq (Finset.union_subset hs ht),
    entropy_eq (Finset.inter_subset_left.trans hs)]
  let F (U : Finset Site) (σ : Config) := Real.log ((cube n).dens U σ)
  have h₁ := (cube n).expect_sub (F := fun σ => F (S ∪ T) σ + F (S ∩ T) σ - F S σ) (G := F T)
    (((hl _).add (hl _)).sub (hl _)) (hl _)
  have h₂ := (cube n).expect_sub (F := fun σ => F (S ∪ T) σ + F (S ∩ T) σ) (G := F S)
    ((hl _).add (hl _)) (hl _)
  have h₃ := (cube n).expect_add (F := F (S ∪ T)) (G := F (S ∩ T)) (hl _) (hl _)
  change _ = (cube n).expect fun σ => F (S ∪ T) σ + F (S ∩ T) σ - F S σ - F T σ
  rw [h₁,h₂,h₃]
  change -(cube n).expect (F S) + -(cube n).expect (F T) - -(cube n).expect (F (S ∪ T)) -
    -(cube n).expect (F (S ∩ T)) = _
  ring

theorem entropy_submodular (hs : S ⊆ box n) (ht : T ⊆ box n) :
    entropy (sample n) (S ∩ T) + entropy (sample n) (S ∪ T) ≤
      entropy (sample n) S + entropy (sample n) T := by
  linarith only [entropy_gap hs ht,(cube n).expect_info_nonneg S T]

/-- A submodular function of all finite sets. Sites outside the cube are ignored. -/
theorem submodular (n : ℕ) : Submodular fun A => entropy (sample n) (A ∩ box n) := by
  intro A B
  dsimp only
  rw [Finset.inter_inter_distrib_right,Finset.union_inter_distrib_right]
  exact entropy_submodular Finset.inter_subset_right Finset.inter_subset_right

theorem inter_eq (h : Disjoint P Q) : (J ∪ P) ∩ (J ∪ Q) = J := by
  rw [← Finset.union_inter_distrib_left,Finset.disjoint_iff_inter_eq_empty.mp h,Finset.union_empty]

theorem union_eq (J P Q : Finset Site) : (J ∪ P) ∪ (J ∪ Q) = (J ∪ P) ∪ Q := by
  rw [Finset.union_union_union_comm,Finset.union_self,Finset.union_assoc]

theorem cmi_eq (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    cmi (sample n) J P Q = (cube n).expect ((cube n).info (J ∪ P) (J ∪ Q)) := by
  rw [← entropy_gap (Finset.union_subset hj hp) (Finset.union_subset hj hq),inter_eq h,union_eq,cmi]

theorem cmi_nonneg (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    0 ≤ cmi (sample n) J P Q :=
  (cmi_eq hj hp hq h).symm ▸ (cube n).expect_info_nonneg _ _

theorem point_eq (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    ∀ᵐ σ ∂(sample n).toMeasure,
      point (sample n) J P Q σ = (cube n).info (J ∪ P) (J ∪ Q) σ := by
  have ha := Finset.union_subset hj hp
  have hb := Finset.union_subset hj hq
  filter_upwards [(cube_fits (Finset.union_subset ha hq)).score,(cube_fits hj).score,
    (cube_fits ha).score,(cube_fits hb).score] with σ h₁ h₂ h₃ h₄
  rw [point,Weight.info,h₁,h₂,h₃,h₄,inter_eq h,union_eq]

theorem info_depends (w : Weight) (h : S ∪ T ⊆ J) : DependsOn (w.info S T) (J : Set Site) := by
  intro σ τ hs
  have hh (U : Finset Site) (hu : U ⊆ S ∪ T) : w.dens U σ = w.dens U τ :=
    w.dens_depends U fun x hx => hs x (h (hu hx))
  rw [Weight.info,Weight.info,hh _ (Finset.Subset.refl _),hh S Finset.subset_union_left,
    hh T Finset.subset_union_right,hh (S ∩ T) (Finset.inter_subset_left.trans
      Finset.subset_union_left)]

theorem integral_point (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    (∫ σ, point (sample n) J P Q σ ∂(sample n).toMeasure) = cmi (sample n) J P Q := by
  rw [integral_congr_ae (point_eq hj hp hq h),cmi_eq hj hp hq h]
  exact cube_integral (Finset.Subset.refl _) ((cube n).continuous_info _ _)
    (info_depends _ (Finset.union_subset (Finset.union_subset hj hp) (Finset.union_subset hj hq)))

/-- For a resampled window this is the entropy already used for Gibbs states. -/
theorem entropy_window (h : ResamplesWindow betaChi S ν) :
    entropy ν S = Layer.marginalEntropy ν S := by
  have hm := (continuous_read (N := 2) S).measurable
  have hw := (windowDensity 2 S (betaChi,ν)).continuous
  have he : ν.toMeasure.map (read S) = (reference 2 S).withDensity
      (fun η => ENNReal.ofReal (windowDensity 2 S (betaChi,ν) η)) := marginal_eq_withDensity h
  have hp : IsProbabilityMeasure (ν.toMeasure.map (read S)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hr : (ν.toMeasure.map (read S)).rnDeriv (reference 2 S) =ᵐ[reference 2 S]
      fun η => ENNReal.ofReal (windowDensity 2 S (betaChi,ν) η) := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ hw.measurable.ennreal_ofReal
  have ha : ν.toMeasure.map (read S) ≪ reference 2 S := he ▸ withDensity_absolutelyContinuous _ _
  rw [entropy,Layer.marginalEntropy,toReal_klDiv_of_measure_eq ha (by simp),
    integral_map hm.aemeasurable (measurable_llr _ _).aestronglyMeasurable]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [ae_of_ae_map hm.aemeasurable (ha.ae_eq hr)] with σ hσ
  rw [llr,hσ,ENNReal.toReal_ofReal (windowDensity_pos _ _ _).le]

theorem entropy_interior (h : neighborhood S ⊆ box n) :
    entropy (sample n) S = Layer.marginalEntropy (sample n) S :=
  entropy_window fun F => integral_resample_of_interior _ h 0 XY.aligned (observe F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
