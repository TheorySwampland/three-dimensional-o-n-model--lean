module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Layer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Realize the conditional classical information and its density
by the true finite-volume weight.
Classical information costs for the recorded plane in a row.
Both the amplitude and its logarithmic excess are evaluated under
the same finite-volume law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume

open Filter MeasureTheory
open scoped Topology
open InformationTheory StatisticalMechanics PhaseDiagram UniqueCFT.Entropy
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Detect.Displacement.Report
open Equator.Prior (point)
open Equator.Prior.Volume (Weight Config inter_eq union_eq info_depends)

variable (β : ℝ)
variable {n : ℕ} {S T J P Q : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem entropy_eq (h : S ⊆ box n) :
    Equator.Prior.entropy (sample β n) S = -(cube β n).expect fun σ => Real.log ((cube β n).dens S σ) :=
  (cube_fits β h).entropy

theorem entropy_gap (hs : S ⊆ box n) (ht : T ⊆ box n) :
    Equator.Prior.entropy (sample β n) S + Equator.Prior.entropy (sample β n) T - Equator.Prior.entropy (sample β n) (S ∪ T) -
      Equator.Prior.entropy (sample β n) (S ∩ T) = (cube β n).expect ((cube β n).info S T) := by
  have hl := (cube β n).continuous_log
  rw [entropy_eq β hs,entropy_eq β ht,entropy_eq β (Finset.union_subset hs ht),
    entropy_eq β (Finset.inter_subset_left.trans hs)]
  let F (U : Finset Site) (σ : Config) := Real.log ((cube β n).dens U σ)
  have h₁ := (cube β n).expect_sub (F := fun σ => F (S ∪ T) σ + F (S ∩ T) σ - F S σ) (G := F T)
    (((hl _).add (hl _)).sub (hl _)) (hl _)
  have h₂ := (cube β n).expect_sub (F := fun σ => F (S ∪ T) σ + F (S ∩ T) σ) (G := F S)
    ((hl _).add (hl _)) (hl _)
  have h₃ := (cube β n).expect_add (F := F (S ∪ T)) (G := F (S ∩ T)) (hl _) (hl _)
  change _ = (cube β n).expect fun σ => F (S ∪ T) σ + F (S ∩ T) σ - F S σ - F T σ
  rw [h₁,h₂,h₃]
  change -(cube β n).expect (F S) + -(cube β n).expect (F T) - -(cube β n).expect (F (S ∪ T)) -
    -(cube β n).expect (F (S ∩ T)) = _
  ring

theorem entropy_submodular (hs : S ⊆ box n) (ht : T ⊆ box n) :
    Equator.Prior.entropy (sample β n) (S ∩ T) + Equator.Prior.entropy (sample β n) (S ∪ T) ≤
      Equator.Prior.entropy (sample β n) S + Equator.Prior.entropy (sample β n) T := by
  linarith only [entropy_gap β hs ht,(cube β n).expect_info_nonneg S T]

/-- A submodular function of all finite sets. Sites outside the cube are ignored. -/
theorem submodular (n : ℕ) : Submodular fun A => Equator.Prior.entropy (sample β n) (A ∩ box n) := by
  intro A B
  dsimp only
  rw [Finset.inter_inter_distrib_right,Finset.union_inter_distrib_right]
  exact entropy_submodular β Finset.inter_subset_right Finset.inter_subset_right

theorem cmi_eq (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    Equator.Prior.cmi (sample β n) J P Q = (cube β n).expect ((cube β n).info (J ∪ P) (J ∪ Q)) := by
  rw [← entropy_gap β (Finset.union_subset hj hp) (Finset.union_subset hj hq),inter_eq h,union_eq,Equator.Prior.cmi]

theorem cmi_nonneg (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    0 ≤ Equator.Prior.cmi (sample β n) J P Q :=
  (cmi_eq β hj hp hq h).symm ▸ (cube β n).expect_info_nonneg _ _

theorem point_eq (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    ∀ᵐ σ ∂(sample β n).toMeasure,
      point (sample β n) J P Q σ = (cube β n).info (J ∪ P) (J ∪ Q) σ := by
  have ha := Finset.union_subset hj hp
  have hb := Finset.union_subset hj hq
  filter_upwards [(cube_fits β (Finset.union_subset ha hq)).score,(cube_fits β hj).score,
    (cube_fits β ha).score,(cube_fits β hb).score] with σ h₁ h₂ h₃ h₄
  rw [point,Weight.info,h₁,h₂,h₃,h₄,inter_eq h,union_eq]

theorem integral_point (hj : J ⊆ box n) (hp : P ⊆ box n) (hq : Q ⊆ box n) (h : Disjoint P Q) :
    (∫ σ, point (sample β n) J P Q σ ∂(sample β n).toMeasure) = Equator.Prior.cmi (sample β n) J P Q := by
  rw [integral_congr_ae (point_eq β hj hp hq h),cmi_eq β hj hp hq h]
  exact cube_integral β (Finset.Subset.refl _) ((cube β n).continuous_info _ _)
    (info_depends _ (Finset.union_subset (Finset.union_subset hj hp) (Finset.union_subset hj hq)))

/-- For a resampled window this is the entropy already used for Gibbs states. -/
theorem entropy_window (h : ResamplesWindow β S ν) :
    Equator.Prior.entropy ν S = Layer.marginalEntropy β ν S := by
  have hm := (continuous_read (N := 2) S).measurable
  have hw := (windowDensity 2 S (β,ν)).continuous
  have he : ν.toMeasure.map (read S) = (reference 2 S).withDensity
      (fun η => ENNReal.ofReal (windowDensity 2 S (β,ν) η)) := marginal_eq_withDensity h
  have hp : IsProbabilityMeasure (ν.toMeasure.map (read S)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hr : (ν.toMeasure.map (read S)).rnDeriv (reference 2 S) =ᵐ[reference 2 S]
      fun η => ENNReal.ofReal (windowDensity 2 S (β,ν) η) := by
    rw [he]
    exact Measure.rnDeriv_withDensity _ hw.measurable.ennreal_ofReal
  have ha : ν.toMeasure.map (read S) ≪ reference 2 S := he ▸ withDensity_absolutelyContinuous _ _
  rw [Equator.Prior.entropy,Layer.marginalEntropy,toReal_klDiv_of_measure_eq ha (by simp),
    integral_map hm.aemeasurable (measurable_llr _ _).aestronglyMeasurable]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [ae_of_ae_map hm.aemeasurable (ha.ae_eq hr)] with σ hσ
  rw [llr,hσ,ENNReal.toReal_ofReal (windowDensity_pos _ _ _).le]

theorem entropy_interior (h : neighborhood S ⊆ box n) :
    Equator.Prior.entropy (sample β n) S = Layer.marginalEntropy β (sample β n) S :=
  entropy_window β fun F => integral_resample_of_interior _ h 0 XY.aligned (observe F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open MeasureTheory UniqueCFT.Entropy
open Equator.Prior (Cut flat point)

def Amplitude : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ) (n : ℕ) Z A B T, Cut n Z A B T →
    record β n Z A ≤ K * (1 + Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) +
      Equator.Prior.cmi (sample β n) (flat Z) (flat A ∪ flat B) T)

def excess (β : ℝ) (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site)
    (σ : SpinConfiguration 2) : ℝ :=
  max 0 (point (sample β n) (flat Z) (flat A) (flat B) σ / 2 +
    point (sample β n) (flat Z) (flat A ∪ flat B) T σ)

def Small : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (n : ℕ) Z A B T, Cut n Z A B T →
    ∀ K : ℝ, 0 ≤ K → (∫ σ, excess β n Z A B T σ ^ p ∂(sample β n).toMeasure) ≤ K ^ p →
      record β n Z A ≤ C * (1 + K) *
        min 1 (Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B)) ^ (1 - 1/p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
