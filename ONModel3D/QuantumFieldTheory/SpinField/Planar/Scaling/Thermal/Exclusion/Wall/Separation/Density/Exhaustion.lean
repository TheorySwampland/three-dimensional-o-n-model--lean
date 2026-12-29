module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Thick
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Probability.Martingale.Convergence

/-! Bounded exterior observations may use all spins in an unbounded
region. Approximate them by bounded observations of finite subsets
of the same region at the given lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState shift)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : ι → Observable} {C : ℝ} {i k : Fin 3} {a b : ι → ℤ} {q : ℕ}

open StatisticalMechanics CenterPlane

def Tested (D : Set Site) (W : Observable) : Prop :=
  Measurable W ∧ DependsOn W D ∧ ∀ σ, |W σ| ≤ 1

theorem Tested.bounded {D : Set Site} {W : Observable} (hw : Tested D W) :
    IsBoundedObservable W :=
  ⟨hw.1,1,hw.2.2⟩

theorem Tested.approx (ν : ProbabilityMeasure (SpinConfiguration 2))
    {D : Set Site} {W : Observable} (hw : Tested D W) :
    ∃ F : ℕ → Observable, (∀ m, Local D (F m) ∧ ∀ σ, |F m σ| ≤ 1) ∧
      ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun m => F m σ) atTop (𝓝 (W σ)) := by
  let E (m : ℕ) := D ∩ (box m : Set Site)
  have hm : Monotone fun m => observed 2 (E m) := fun _ _ hab =>
    observed_mono fun _ hy =>
      ⟨hy.1,monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ hab hy.2⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (SpinConfiguration 2)) :=
    ⟨fun m => observed 2 (E m),hm,fun _ => observed_le _ _⟩
  have he : (⨆ m, ℱ m) = observed 2 D := iSup_observed _ _
  have hl := tendsto_ae_condExp (μ := ν.toMeasure) (ℱ := ℱ) W
  rw [he,condExp_of_stronglyMeasurable (observed_le _ _)
    (measurable_observed hw.1 hw.2.1).stronglyMeasurable (hw.bounded.integrable ν)] at hl
  let F (m : ℕ) (σ : SpinConfiguration 2) :=
    min 1 (max (-1) ((ν.toMeasure[W | ℱ m]) σ))
  refine ⟨F,fun m => ?_,?_⟩
  · have hf : Measurable[observed 2 (E m)] (F m) :=
      measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
    have hb (σ) : |F m σ| ≤ 1 := abs_le.mpr
      ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
    exact ⟨⟨⟨hf.mono (observed_le _ _) le_rfl,1,hb⟩, E m,
      (box m).finite_toSet.inter_of_right _,Set.inter_subset_left,
      dependsOn_of_observed hf⟩,hb⟩
  · filter_upwards [hl] with σ hσ
    have h := abs_le.mp (hw.2.2 σ)
    have h₁ := (tendsto_const_nhds (x := (-1:ℝ))).max hσ
    have h₂ := (tendsto_const_nhds (x := (1:ℝ))).min h₁
    rwa [max_eq_right h.1,min_eq_right h.2] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
