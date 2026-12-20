module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A countable local input determines a probability measure for each
independent mark. Measurability of the full product follows by testing
finite cylinders. This applies both to labels on bonds and to pairings
at sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory

variable {Ω I X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_marks [Countable X] [MeasurableSingletonClass X]
    (d : X → ProbabilityMeasure Y) {r : Ω → I → X}
    (hr : ∀ i, Measurable fun ω => r ω i) :
    Measurable fun ω => Measure.infinitePi (fun i => (d (r ω i)).toMeasure) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_measurableCylinders (α := fun _ : I => Y)).symm
    isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨J,S,hS,rfl⟩ := (mem_measurableCylinders _).mp hs
  simp only [Measure.infinitePi_cylinder (X := fun _ : I => Y) (s := J) _ hS]
  exact (measurable_of_countable (fun v : ↥J → X =>
    (Measure.pi fun i => (d (v i)).toMeasure) S)).comp
    (Measurable.of_eval fun i => hr i.val)

theorem preserving_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {g : X → Y} {K : A → Measure X}
    {L : B → Measure Y} (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (hK : Measurable K) (hL : Measurable L) (h : ∀ a, (K a).map g = L (f a)) :
    MeasurePreserving g (μ.bind K) (ν.bind L) := by
  refine ⟨hg,?_⟩
  rw [Measure.map_bind hK.aemeasurable hg.aemeasurable,funext h,← hf.map_eq,
    Measure.bind_map hf.measurable.aemeasurable hL.aemeasurable]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
