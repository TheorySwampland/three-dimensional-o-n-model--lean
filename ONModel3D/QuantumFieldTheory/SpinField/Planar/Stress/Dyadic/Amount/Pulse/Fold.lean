module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.True
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Factor

/-! The original observation and the two residuals are read from one
Gaussian sample. Dropping the residual coordinates recovers the
true pinned information, with the same signal and prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open Posterior.Precision

abbrev PanelIndex (I A B : Type) := (I × Fin 2) ⊕ (A ⊕ B)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I A B : Type} (μ : Grid.Law)

def foldReport (S U V : Finset Site) (G : PanelIndex I A B → Observable)
    (p : Precision.Sample (SpinConfiguration 2) (PanelIndex I A B)) :
    View (Pattern 2 S × Noise I) (A → ℝ) (B → ℝ) (Pattern 2 V) × Pattern 2 U :=
  let y := Precision.report G p
  (((((read S p.1, y ∘ Sum.inl), fun a => y (.inr (.inl a))),
    fun b => y (.inr (.inr b))), read V p.1), read U p.1)

variable (S U V : Finset Site) {G : PanelIndex I A B → Observable}

theorem measurable_foldReport (hg : ∀ i, Measurable (G i)) :
    Measurable (foldReport S U V G) := by
  have hy := measurable_report hg
  have h (j) := (measurable_pi_apply j).comp hy
  exact (((((continuous_read S).measurable.comp measurable_fst).prodMk
    (Measurable.of_eval fun i => h (.inl i))).prodMk
    (Measurable.of_eval fun a => h (.inr (.inl a)))).prodMk
    (Measurable.of_eval fun b => h (.inr (.inr b)))).prodMk
    ((continuous_read V).measurable.comp measurable_fst) |>.prodMk
    ((continuous_read U).measurable.comp measurable_fst)

theorem foldReport_keep (p : Precision.Sample (SpinConfiguration 2) (PanelIndex I A B)) :
    Prod.map keep id (foldReport S U V G p) =
      capture S U V (fun i => G (.inl i)) (regroup p).1 := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
  funext i
  exact report_apply G p (.inl i)

theorem foldReport_visible (p : Precision.Sample (SpinConfiguration 2) (PanelIndex I A B)) :
    (foldReport S U V G p).1.1 =
      triple (read S) (fun i => G (.inl i)) (fun a => G (.inr (.inl a)))
        (fun b => G (.inr (.inr b))) p := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_
  · funext i
    change Precision.report G p (.inl i) = Precision.report
      (fun j => G (.inl j)) (regroup p).1 i
    simp only [report_apply, regroup, Function.comp_apply]
  · funext a
    simp only [foldReport, triple, blocks_apply, Function.comp_apply, report_apply,
      Precision.two, Precision.scale, Sum.elim_inl, Real.sqrt_one, one_mul, regroup]
  · funext b
    simp only [foldReport, triple, blocks_apply, Function.comp_apply, report_apply,
      Precision.two, Precision.scale, Sum.elim_inr, Real.sqrt_one, one_mul, regroup]

variable [Fintype I] [Fintype A] [Fintype B]

def folded (μ : Grid.Law) (S U V : Finset Site) (G : PanelIndex I A B → Observable) :=
  (μ.toMeasure.prod (Heat.noise (PanelIndex I A B))).map (foldReport S U V G)

instance folded_finite : IsFiniteMeasure (folded μ S U V G) := by
  unfold folded
  infer_instance

theorem folded_fst_one (hg : ∀ i, Measurable (G i)) :
    (folded μ S U V G).fst = (μ.toMeasure.prod (Heat.noise (PanelIndex I A B))).map
      (Prod.fst ∘ foldReport S U V G) := by
  rw [folded, Measure.fst, Measure.map_map measurable_fst (measurable_foldReport S U V hg)]

theorem folded_fst (hg : ∀ i, Measurable (G i)) :
    (folded μ S U V G).fst.fst =
      (μ.toMeasure.prod (Heat.noise (PanelIndex I A B))).map
        (triple (read S) (fun i => G (.inl i)) (fun a => G (.inr (.inl a)))
          (fun b => G (.inr (.inr b)))) := by
  rw [folded_fst_one μ S U V hg, Measure.fst,
    Measure.map_map measurable_fst (measurable_fst.comp (measurable_foldReport S U V hg))]
  congr 1
  funext p
  exact foldReport_visible S U V p

theorem folded_keep (hg : ∀ i, Measurable (G i)) :
    (folded μ S U V G).map (Prod.map keep id) =
      (μ.toMeasure.prod (Grid.noise I)).map (capture S U V (fun i => G (.inl i))) := by
  have hp : MeasurePreserving (fun p => (regroup p).1)
      (μ.toMeasure.prod (Heat.noise (PanelIndex I A B))) (μ.toMeasure.prod (Grid.noise I)) :=
    measurePreserving_fst.comp (preserving_regroup (K := I × Fin 2) (I := A ⊕ B) μ)
  rw [folded, Measure.map_map (measurable_keep.prodMap measurable_id)
    (measurable_foldReport S U V hg), ← hp.map_eq,
    Measure.map_map (measurable_capture S U V (fun i => hg (.inl i))) hp.measurable]
  congr 1
  funext p
  exact foldReport_keep S U V p

theorem folded_excess (hg : ∀ i, Measurable (G i)) :
    excess ((folded μ S U V G).map (Prod.map keep id)) measurable_fst =
      trueInfo μ S U V (fun i => G (.inl i)) :=
  excess_congr measurable_fst (folded_keep μ S U V hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
