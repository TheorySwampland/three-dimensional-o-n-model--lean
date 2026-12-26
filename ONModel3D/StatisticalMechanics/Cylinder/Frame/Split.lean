module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Uniform

/-! Disintegrate Haar probability into a uniform first direction and an independent stabilizer frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame

open MeasureTheory Vacuum Direction PhaseDiagram
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+}

def assemble (p : Spin N × H N) := pick p.1 * p.2.val

theorem measurable_assemble (N : ℕ+) : Measurable (assemble (N := N)) :=
  ((measurable_pick N).comp measurable_fst).mul (measurable_subtypeVal.comp measurable_snd)

theorem assemble_column (p : Spin N × H N) : column (assemble p) = p.1 := by
  rw [assemble, column_mul, (stabilizer _).mp p.2.property, act_north, pick_spec]

theorem fiber {S : Set (GroupO N)} (hS : MeasurableSet S) (g : GroupO N) :
    haar (H N) {h : H N | assemble (column g, h) ∈ S} =
      haar (H N) {h : H N | g * h.val ∈ S} := by
  obtain ⟨k, hk⟩ := same_column (pick_spec (column g)).symm
  have hm : Measurable (fun h : H N => g * h.val) :=
    measurable_const.mul measurable_subtypeVal
  have he : {h : H N | assemble (column g, h) ∈ S} =
      (fun h => k * h) ⁻¹' {h : H N | g * h.val ∈ S} := by
    ext h
    change pick (column g) * h.val ∈ S ↔ g * (k * h).val ∈ S
    rw [hk, mul_assoc]
    rfl
  rw [he]
  exact (measurePreserving_mul_left _ k).measure_preimage (hm hS).nullMeasurableSet

theorem right_product (N : ℕ+) :
    MeasurePreserving (fun p : GroupO N × H N => p.1 * p.2.val)
      ((haar (GroupO N)).prod (haar (H N))) (haar (GroupO N)) := by
  have hm : Measurable fun p : GroupO N × H N => p.1 * p.2.val :=
    measurable_fst.mul (measurable_subtypeVal.comp measurable_snd)
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS)]
  have he (k : H N) : haar (GroupO N)
      ((fun x => (x,k)) ⁻¹' (fun p : GroupO N × H N => p.1 * p.2.val) ⁻¹' S) =
      haar (GroupO N) S :=
    (measurePreserving_mul_right _ k.val).measure_preimage hS.nullMeasurableSet
  simp only [he, lintegral_const, measure_univ, mul_one]

theorem split (N : ℕ+) : MeasurePreserving assemble
    ((sphereLaw N).prod (haar (H N))) (haar (GroupO N)) := by
  have hp := (uniform N).prod (MeasurePreserving.id (haar (H N)))
  have hq := right_product N
  refine ⟨measurable_assemble N, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (measurable_assemble N) hS,
    ← hp.measure_preimage ((measurable_assemble N hS).nullMeasurableSet),
    ← hq.measure_preimage hS.nullMeasurableSet, Measure.prod_apply
      (hp.measurable (measurable_assemble N hS)), Measure.prod_apply (hq.measurable hS)]
  exact lintegral_congr_ae (ae_of_all _ fun g => fiber hS g)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame
end
