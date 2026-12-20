module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Ergodic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.EvenMix

/-! Translation of a single table and the joint reading on disjoint
edge sets, scalar-phase/README.md (5) and (9). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

theorem shift_cylinder_table (β : ℝ) (z : Site) (S : Finset LatticeBond) (a : ↥S → Digit) :
    ∃ c : ↥(moveEdges z S) → Digit, shiftLine z ⁻¹' cylinder S a = cylinder (moveEdges z S) c ∧
      ∀ σ : Spins, table β (moveEdges z S) c σ = table β S a (shift z σ) := by
  let e : ↥S ≃ ↥(moveEdges z S) := Finset.equivMap (moveEdge z).toEmbedding S
  refine ⟨a ∘ e.symm, ?_, ?_⟩
  · ext ω
    change (∀ i : ↥S, ω (moveEdge z i.val) = a i) ↔
      ∀ j : ↥(moveEdges z S), ω j.val = a (e.symm j)
    rw [← e.forall_congr_right]
    simp only [Equiv.symm_apply_apply]
    rfl
  · intro σ
    rw [table_apply, table_apply, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    change factor β (moveEdge z i.val) (a i) σ = _
    rw [factor_apply,moveEdge_bond,factor_apply]

theorem inter_cylinder_table (β : ℝ) {S T : Finset LatticeBond} (hd : Disjoint S T)
    (a : ↥S → Digit) (b : ↥T → Digit) :
    ∃ c : ↥(S ∪ T) → Digit, cylinder S a ∩ cylinder T b = cylinder (S ∪ T) c ∧
      ∀ σ : Spins, table β (S ∪ T) c σ = table β S a σ * table β T b σ := by
  let e := Equiv.Finset.union S T hd
  refine ⟨Sum.elim a b ∘ e.symm, ?_, ?_⟩
  · ext ω
    change ((∀ i : ↥S, ω i.val = a i) ∧ (∀ j : ↥T, ω j.val = b j)) ↔
      ∀ i : ↥(S ∪ T), ω i.val = Sum.elim a b (e.symm i)
    rw [← e.forall_congr_right]
    simp only [Equiv.symm_apply_apply,Sum.forall]
    rfl
  · intro σ
    rw [table_apply, table_apply, table_apply, ← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rfl

variable {μ : Measure Line} {β : ℝ}

theorem line_stationary [IsFiniteMeasure μ] (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a)) (z : Site) :
    MeasurePreserving (shiftLine z) μ μ := by
  refine ⟨measurable_shiftLine z,line_measure_ext_real fun S a => ?_⟩
  obtain ⟨c,hc,ht⟩ := shift_cylinder_table β z S a
  rw [map_measureReal_apply (measurable_shiftLine z) (measurableSet_cylinder S a), hc,h,h]
  have hm := integral_translate z (state b β) (table β S a).continuous
  rw [(translationInvariant_iff _).mp (state_stationary b hb.le) z] at hm
  simpa only [readings,ht] using hm.symm

theorem line_mixing (b : Colour) (hb : 0 < β)
    (h : ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
      μ.real (cylinder S a) = readings (state b β) (table β S a)) :
    LineMixing μ := by
  intro S a T d
  rw [h S a,h T d]
  refine (even_mixing b hb (table_even β S a) (table_even β T d)).congr' ?_
  filter_upwards [eventually_disjoint S T] with z hz
  obtain ⟨c,hc,ht⟩ := shift_cylinder_table β z T d
  obtain ⟨f,hf,hu⟩ := inter_cylinder_table β hz a c
  rw [hc,hf,h,readings]
  simp_rw [hu,ht]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
