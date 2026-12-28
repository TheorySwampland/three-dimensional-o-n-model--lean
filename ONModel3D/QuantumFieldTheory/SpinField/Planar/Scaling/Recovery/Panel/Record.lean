module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Recover

/-! Pass between the joint law of two genuine spin records and
the full-lattice realization of a Gaussian panel on the first record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel

open Critical NonGaussian MeasureTheory StatisticalMechanics InformationTheory
open Scaling.Equator.Window Stress.Fixed.Construction.Displacement.Report
open LayerBridge.Exterior (read continuous_read)
open White.Predict (Coord noisy measurable_noisy joint observe measurable_observe)
open Recovery.Layer (pair pair_fst pair_snd panelCost)
local notation "Ω" => SpinConfiguration 2

variable {A B : Finset Site} {Y : Ramp.Panel}

theorem fill {E : Type} {U : Ω → E} (hU : DependsOn U (A : Set Site)) (τ σ : Ω) :
    U (fillRegion A τ (read A σ)) = U σ := by
  apply hU
  intro i hi
  simp [fillRegion,LayerBridge.Exterior.read,show i ∈ A from hi]

def experiment (τ : Ω) (A : Finset Site) (X : ℝ) (Y : Ramp.Panel)
    (p : Pattern 2 A × Gaussian.Table (Coord Y)) :=
  noisy X Y (fillRegion A τ p.1,p.2)

theorem measurable_experiment (τ : Ω) (A : Finset Site) (X : ℝ) (Y : Ramp.Panel) :
    Measurable (experiment τ A X Y) :=
  (measurable_noisy X Y).comp ((continuous_fill A τ).measurable.prodMap measurable_id)

theorem experiment_eq (τ : Ω) (X : ℝ) (h : Y.support ⊆ A) (σ : Ω)
    (ξ : Gaussian.Table (Coord Y)) :
    experiment τ A X Y (read A σ,ξ) = noisy X Y (σ,ξ) := by
  simp only [experiment,noisy,fill ((White.Predict.vector_dependsOn X Y).mono
    (Finset.coe_subset.mpr h))]

theorem measured (ν : ProbabilityMeasure Ω) (τ : Ω) (X : ℝ) (B : Finset Site)
    (h : Y.support ⊆ A) :
    ((pair ν A B).fst.prod (Gaussian.law (Coord Y))).map (experiment τ A X Y) =
      (ν.toMeasure.prod (Gaussian.law (Coord Y))).map (noisy X Y) := by
  let γ := Gaussian.law (Coord Y)
  have hm := (continuous_read (N := 2) A).measurable
  have he := Measure.map_prod_map ν.toMeasure γ hm measurable_id
  rw [Measure.map_id] at he
  rw [pair_fst,he,Measure.map_map (measurable_experiment τ A X Y) (hm.prodMap measurable_id)]
  exact congrArg (fun F => (ν.toMeasure.prod γ).map F) (funext fun p =>
    experiment_eq τ X h p.1 p.2)

theorem measured_joint (ν : ProbabilityMeasure Ω) (τ : Ω) (X : ℝ) (B : Finset Site)
    (h : Y.support ⊆ A) :
    joint (pair ν A B) (Gaussian.law (Coord Y)) (experiment τ A X Y) =
      (ν.toMeasure.prod (Gaussian.law (Coord Y))).map fun p => (noisy X Y p, read B p.1) := by
  let γ := Gaussian.law (Coord Y)
  have hm := (continuous_read (N := 2) A).measurable.prodMk (continuous_read B).measurable
  have he := Measure.map_prod_map ν.toMeasure γ hm measurable_id
  rw [Measure.map_id] at he
  rw [joint,pair,he,Measure.map_map (measurable_observe (measurable_experiment τ A X Y))
    (hm.prodMap measurable_id)]
  exact congrArg (fun F => (ν.toMeasure.prod γ).map F) (funext fun p =>
    Prod.ext (experiment_eq τ X h p.1 p.2) rfl)

theorem cost_eq (ν : ProbabilityMeasure Ω) (τ : Ω) (X : ℝ) (B : Finset Site)
    (h : Y.support ⊆ A) :
    klDiv (joint (pair ν A B) (Gaussian.law (Coord Y)) (experiment τ A X Y))
      ((((pair ν A B).fst.prod (Gaussian.law (Coord Y))).map
        (experiment τ A X Y)).prod (pair ν A B).snd) = panelCost ν X Y B := by
  rw [measured_joint ν τ X B h,measured ν τ X B h,pair_snd]
  rfl

theorem pair_probability (ν : ProbabilityMeasure Ω) (A B : Finset Site) :
    IsProbabilityMeasure (pair ν A B) :=
  (Measure.isProbabilityMeasure_map_iff
    ((continuous_read (N := 2) A).measurable.prodMk (continuous_read B).measurable).aemeasurable).mpr
      inferInstance

theorem panelCost_ne_top {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (h : Y.support ⊆ A) (hd : Disjoint A B) (X : ℝ) : panelCost ν X Y B ≠ ⊤ := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let : Nonempty (Pattern 2 A) := ⟨read A τ⟩
  let := pair_probability ν A B
  let P := pair ν A B
  have ht := White.Predict.chain P P.fst P.snd (Gaussian.law (Coord Y))
    (measurable_experiment τ A X Y)
  rw [← cost_eq ν τ X B h]
  exact ne_top_of_le_ne_top (Recovery.Layer.pair_info hν hd).1 (le_self_add.trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel
end
