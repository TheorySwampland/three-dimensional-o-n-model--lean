module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conditional

/-! On the single-color endpoint, the Palm average is precisely the
grid reading in lattice units with the common clipping width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

private theorem grid_integrable {ν : Grid.Law} {r : ℕ} {a B D M : ℝ} {P : Grid.Plan}
    (h : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (p : Part) (σ : SpinConfiguration 2) :
    Integrable (fun ω => Grid.centered ν (Grid.root ν M p (P.data ω)) σ) P.law.toMeasure := by
  obtain ⟨L,hL⟩ := h.bounded
  have hm := (h.measurable.centered ν p).comp
    (measurable_id.prodMk (measurable_const (a := σ)))
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Grid.cost a B M P.I (L^12) + Grid.cost a B M P.I (Grid.signalMoment a B)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add ((h.regular ω).root_le ha hB hM (hL ω) p σ)
    ((h.regular ω).controlled_root ha hB hM (hL ω) p).abs_mean)

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

def common (ν : Grid.Law) (p : Part) (b : Bool) : Observable :=
  (Grid.Net.plan W ν (Grid.heights N.k N.D) N.k (N.length b) (N.depth b)).scalars
    ν (N.length b) (N.depth b) ((N.k : ℝ)^3) p

theorem single_eq (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) :
    (∀ σ, Integrable (fun ω => (N.overlay W ν p).single b ω σ) law.toMeasure) ∧
      mean law.toMeasure ((N.overlay W ν p).single b) = N.common W ν p b := by
  let P := Grid.Net.plan W ν (Grid.heights N.k N.D) N.k (N.length b) (N.depth b)
  let X := fun ξ => Grid.centered ν (Grid.root ν (N.depth b) p (P.data ξ))
  let F (ω : Sample) (i : Label) :=
    N.read W ν p ω i ((N.cut ω i).filter fun j => j.1 = b)
  have hi (σ) : Integrable (fun ξ => X ξ σ) P.law.toMeasure :=
    grid_integrable (Grid.Net.valid_plan W _ hν N.hk (N.length_four b) (N.depth_one b))
      (Signal.rate_pos _) (by exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..))
      (N.depth_one b) p σ
  refine (N.palm_publicPlan b).mean_eq (X := X) (F := F) hi ?_
  filter_upwards with ω i hi
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hi
  change N.read W ν p ω i ((N.cut ω i).filter fun j => j.1 = b) =
    Grid.centered ν (Grid.root ν (N.depth b) p (N.design W ν b (N.record b (ω,i))))
  rw [← hb]
  exact N.pure_read W hν p ω i ((N.mem_labels _ _ _).mp hm)

theorem initial_eq (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) :
    (∀ σ, Integrable (fun ω => ((N.overlay W ν p).update b).initial ω σ) law.toMeasure) ∧
      mean law.toMeasure ((N.overlay W ν p).update b).initial = N.common W ν p (!b) := by
  rw [show ((N.overlay W ν p).update b).initial = (N.overlay W ν p).single (!b) from
    funext fun ω => (N.inactive W ν p ω).initial_eq b]
  exact N.single_eq W hν p _

theorem integrable_law {b : Bool} {u : Site} {p : Part} {σ : SpinConfiguration 2}
    (h : Integrable (fun ω => N.changes W ν p b ω u σ) (N.palmLaw b).toMeasure) :
    Integrable (fun ω => N.changes W ν p b ω u σ) law.toMeasure := by
  let f (ω : Sample) := N.changes W ν p b ω u σ
  have he : (N.gate b).indicator f = f := by
    funext ω
    by_cases hw : ω ∈ N.gate b
    · exact Set.indicator_of_mem hw _
    · rw [Set.indicator_of_notMem hw]
      exact (congrFun (N.changes_zero b W ν p hw u) σ).symm
  have hi : IntegrableOn f (N.gate b) law.toMeasure :=
    (integrable_smul_measure (c := (ENNReal.ofReal (N.intensity b))⁻¹)
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (N.intensity_pos b)).ne')).mp h
  change Integrable f law.toMeasure
  rw [← he]
  exact (integrable_indicator_iff (N.measurable_gate b)).mpr hi

/-- Insert every report of color b and re-root each change at its
marked cell. Both color choices end at the same random table. -/
theorem insert_eq (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool)
    {r : ℕ} (hr : N.reach ≤ r)
    (hf : ∀ u ∈ box r, ∀ σ, Integrable (fun ω => N.changes W ν p b ω u σ)
      (N.palmLaw b).toMeasure) :
    mean law.toMeasure (N.overlay W ν p).joint - N.common W ν p (!b) =
      shiftSum r (restore (N.palmLaw b).toMeasure (N.intensity b) (N.changes W ν p b)) := by
  have hi := N.initial_eq W hν p b
  have hu : ((N.overlay W ν p).update b).Regular law.toMeasure r :=
    ⟨N.ordered W ν p hr b,N.stationary W hν p r b,
      fun u hv σ => N.integrable_law W (hf u hv σ),hi.1⟩
  rw [← N.values_eq_restore,← hu.telescope,Overlay.final_eq,hi.2]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
