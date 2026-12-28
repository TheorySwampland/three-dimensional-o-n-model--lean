module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
public import Mathlib.Topology.UniformSpace.CompactConvergence
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Every continuous scalar measurement on the compact family has
locally uniform convergence along a limit of dilations. There is no
claim of uniform convergence on the entire time axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open TopologicalSpace

variable {S : LatticeFamily} {P Q : FieldLaw 2} {Y : ℕ → FieldLaw 2}
  {G : ℝ → ℝ} {s : ℕ → ℝ} {η c C : ℝ}

theorem metrizable_of_compact {K : Set (FieldLaw 2)} (hk : IsCompact K) :
    MetrizableSpace ↥K := by
  let f : FieldLaw 2 → ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ) :=
    fun Y => Y.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  have hco : Continuous (f ∘ (Subtype.val : ↥K → FieldLaw 2)) := hc.comp continuous_subtypeVal
  exact (hco.isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding.metrizableSpace

theorem Growth.joint_action (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) :
    Continuous (fun w : ↥(family S) × ℝ => action w.2 w.1.val) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  apply continuous_iff_seqContinuous.mpr
  intro u w hu
  exact hg.moving_action hη hc hC hS (Y := fun i => (u i).1.val)
    (fun i => (u i).1.property) (tendsto_subtype_rng.mp hu.fst_nhds) hu.snd_nhds

theorem Growth.continuousOn_action (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hS : IsRawField S) (t : ℝ) : ContinuousOn (action t) (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u w hu
  exact hg.moving_action hη hc hC hS (Y := fun i => (u i).val)
    (fun i => (u i).property) (tendsto_subtype_rng.mp hu)
    (t := fun _ => t) tendsto_const_nhds

theorem Growth.test_limit (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    {F : FieldLaw 2 → ℝ} (hf : ContinuousOn F (family S)) :
    TendstoLocallyUniformly (fun i t => F (action t (Y i))) (fun t => F (action t P)) atTop := by
  let f : C(↥(family S) × ℝ, ℝ) := ⟨_, hf.comp_continuous (hg.joint_action hη hc hC hS)
    fun w => hg.action_mem hη hc hC hS w.1.property w.2⟩
  let y : ℕ → ↥(family S) := fun i => ⟨_, hY i⟩
  let p : ↥(family S) := ⟨_, hg.closed_limit hη hc hS hY hl⟩
  have hy : Tendsto y atTop (𝓝 p) := tendsto_subtype_rng.mpr hl
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((f.curry.continuous.tendsto p).comp hy)

theorem Orbit.action_flow (h : Orbit P G η) (r t : ℝ) :
    action t (flow P G r) = flow P G (r + t) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨k, W, _, hl, _⟩ := h.extract (R := fun _ => Real.exp r)
    (Eventually.of_forall fun _ => Real.exp_pos r)
  have he : W = flow P G r := tendsto_nhds_unique hl.1 tendsto_const_nhds
  subst W
  exact tendsto_nhds_unique (h.shift (s := fun _ => r) hl t).1 tendsto_const_nhds

theorem Orbit.test_limit (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hm : ∀ r, flow P G r ∈ family S)
    (hl : HasFieldLimit atTop (flow P G ∘ s) Q)
    {F : FieldLaw 2 → ℝ} (hf : ContinuousOn F (family S)) :
    TendstoLocallyUniformly (fun i t => F (flow P G (s i + t)))
      (fun t => F (flow Q (profile Q) t)) atTop := by
  have hlim := hg.test_limit ho.strict.gap hc hC hS (Y := flow P G ∘ s)
    (fun _ => hm _) hl.1 hf
  simp only [Function.comp_apply, ho.action_flow] at hlim
  exact hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
