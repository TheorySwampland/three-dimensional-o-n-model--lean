module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Result

/-! The error of one more label for a boundary state, replica/coefficient.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

open MeasureTheory Filter
open Duration (Window push_nonneg)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- One more positive label after any table of positive labels. The bound does not lose
the mass of the table. -/
theorem mass_error (h : BoundaryState β ν) (hij : i ≠ j) {W f : Window} (hW : 0 ≤ W) (hf : 0 ≤ f)
    {P : Multiset Window} (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass i j ν W P) :
    mass i j ν W (f ::ₘ P) / mass i j ν W P ≤ two i j ν f W ∧
      |mass i j ν W (f ::ₘ P) / mass i j ν W P - two i j ν f W| ≤
        √(P.card * deficit i j ν W f f) := by
  have hl := mass_limit (i := i) (j := j) h W P
  have hc := mass_limit (i := i) (j := j) h W (f ::ₘ P)
  simp only [Multiset.map_cons] at hc
  have hr := hc.div hl hm.ne'
  have ht := two_limit (i := i) (j := j) h f W
  have he : ∀ᶠ n in atTop, Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
      (image n W) (image n f ::ₘ P.map (image n)) /
        Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
          (image n W) (P.map (image n)) ≤
        Graph.two Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
          (image n f) (image n W) ∧
      |Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
        (image n W) (image n f ::ₘ P.map (image n)) /
          Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
            (image n W) (P.map (image n)) -
        Graph.two Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
          (image n f) (image n W)| ≤
        √(P.card * Graph.deficit Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j
          (image n W) (image n f) (image n f)) := by
    filter_upwards [hl.eventually (lt_mem_nhds hm)] with n hn
    simpa only [Multiset.card_map] using
      Row.mass_error hij (fun _ => h.pos.le) (push_nonneg _ hW) (push_nonneg _ hf)
        (P := P.map (image n)) (fun g hg => by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hg
          exact push_nonneg _ (hP w hw)) hn
  exact ⟨le_of_tendsto_of_tendsto hr ht (he.mono fun _ hn => hn.1),
    le_of_tendsto_of_tendsto (hr.sub ht).abs
      ((Real.continuous_sqrt.tendsto _).comp ((deficit_limit h W f f).const_mul _))
      (he.mono fun _ hn => hn.2)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
end
