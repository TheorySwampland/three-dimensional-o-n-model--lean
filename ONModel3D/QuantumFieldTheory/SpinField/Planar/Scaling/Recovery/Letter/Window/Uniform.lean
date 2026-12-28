module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Trial

/-! The finite alphabet is chosen before the microscopic box,
location and terminal radius. Compact families of local readouts
require only one choice of height net and Gaussian grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window

open MeasureTheory Metric
open Quantize (Plan)

variable {U E I : Type} [NormedAddCommGroup U] [MetricSpace E]
    {F : U → E → I × Fin 2 → ℝ}

theorem profile_continuous (hF : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (profile F)) := by
  refine continuous_pi fun i => ?_
  have hu : Continuous fun p : (Near → U) × (Near → E) => (p.1 i.1.1,p.2 i.1.1) :=
    ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd)
  exact (continuous_apply (i.1.2,i.2)).comp (hF.comp hu)

variable [ProperSpace U] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I]

theorem select (π : Measure E) [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π]
    (hF : Continuous (Function.uncurry F)) (M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (S : Finset E) (P : Plan ↥S π), ∀ u : Near → U, ‖u‖ ≤ M → loss P F u ≤ δ := by
  let B := ↥(closedBall (0 : Near → U) M)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : B → (Near → E) → (Near × I) × Fin 2 → ℝ := fun u => profile F u.val
  have hg : Continuous (Function.uncurry G) :=
    (profile_continuous hF).comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R,d,hR,hd',h⟩ := Quantize.uniform hg hd
  obtain ⟨S,P,hp⟩ := Plan.exists_accurate π hR hd'
  refine ⟨S,P,fun u hu => ?_⟩
  exact h ((P.power Near).partition ((Near × I) × Fin 2))
    (hp.power Near).close ⟨u,mem_closedBall.mpr (by rwa [dist_zero_right])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Window
end
