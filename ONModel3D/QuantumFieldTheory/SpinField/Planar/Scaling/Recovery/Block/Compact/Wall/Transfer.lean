module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Density
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Record
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Project the original pair consisting of a full exterior and a
resampled window. Testing the projected density against two independent
configurations gives the diagonal law on the two observation fields. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open Cell (information)
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A D : Finset Site}

theorem record_integral {I : Type} [MeasurableSpace I] {O : Ω → I}
    (hν : InRegion β D ν) (h : A ⊆ D)
    (ho : Measurable O) (hd : DependsOn O (D : Set Site)ᶜ)
    {R : Pattern 2 A × I → ℝ} (hr : Measurable R) :
    (∫ σ, R (read A σ,O σ) ∂ν.toMeasure) =
      ∫ q, ratio β D A ν (q.2,read A q.1) * R (read A q.1,O q.2) ∂ν.toMeasure.prod ν.toMeasure := by
  let L (q : I × Pattern 2 A) := R (q.2,q.1)
  have hl : Measurable L := hr.comp measurable_swap
  have ha := (continuous_read (N := 2) A).measurable
  have hp : (∫ σ, R (read A σ,O σ) ∂ν.toMeasure) =
      ∫ p, R (p.2,O p.1) ∂joint β D A ν := by
    have hm := map_record A (hν D le_rfl) ho hd
    have he := congrArg (fun μ => ∫ p, L p ∂μ) hm
    simp only [integral_map (ho.prodMap measurable_id).aemeasurable hl.aestronglyMeasurable,
      integral_map (ho.prodMk ha).aemeasurable hl.aestronglyMeasurable] at he
    exact he.symm
  let G (p : Ω × Pattern 2 A) := ratio β D A ν p * R (p.2,O p.1)
  have hg : Measurable G := (continuous_ratio β D A ν).measurable.mul
    (hr.comp (measurable_snd.prodMk (ho.comp measurable_fst)))
  have hx : MeasurePreserving (read A) ν.toMeasure (ν.toMeasure.map (read A)) := ⟨ha,rfl⟩
  have hy : MeasurePreserving (fun q : Ω × Ω => (q.2,read A q.1))
      (ν.toMeasure.prod ν.toMeasure) (independent A ν) :=
    ((MeasurePreserving.id _).prod hx).comp Measure.measurePreserving_swap
  rw [hp,joint_density (hν A h).window h,integral_withDensity_eq_integral_toReal_smul
    (continuous_ratio _ _ _ _).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ratio_pos _ _ _ _ _).le,smul_eq_mul]
  have he := integral_map (μ := ν.toMeasure.prod ν.toMeasure)
    hy.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hy.map_eq] at he
  exact he

theorem test (hν : InRegion β D ν) (h : A ⊆ D) (F : Ω × Ω → ℝ)
    (hF : Measurable[(Cell.information (A : Set Site)).prod (Cell.information (D : Set Site)ᶜ)] F) :
    (∫ σ, F (σ,σ) ∂ν.toMeasure) =
      ∫ q, ratio β D A ν (q.2,read A q.1) * F q ∂ν.toMeasure.prod ν.toMeasure := by
  let B := (D : Set Site)ᶜ
  let O := B.domRestrict (π := fun _ => Spin 2)
  have hm : Measurable[MeasurableSpace.comap (Prod.map (read (N := 2) A) O) inferInstance] F := by
    rw [Prod.instMeasurableSpace,MeasurableSpace.comap_prodMap]
    exact hF
  obtain ⟨R,hr,rfl⟩ := hm.exists_eq_measurable_comp
  exact record_integral hν h (Set.measurable_restrict B)
    (Set.dependsOn_domRestrict B) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
