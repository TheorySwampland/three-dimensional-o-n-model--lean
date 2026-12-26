module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Pose
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Branch
import Mathlib.Tactic

/-! Replace the two centers and four leaf noises of one edge from an
independent sample. The centered law is unchanged, including the
dependence of the actual centers on the unreplaced spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

open ProbabilityTheory (gaussianReal)

private theorem copy_preserving {I A : Type} [Fintype I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : I → Prop) [DecidablePred P] :
    MeasurePreserving (fun p : (I → A) × (I → A) => fun i => if P i then p.2 i else p.1 i)
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : I => μ)) (Measure.pi fun _ => μ) := by
  let f (i : I) (x : A × A) := if P i then x.2 else x.1
  have hf (i : I) : MeasurePreserving (f i) (μ.prod μ) μ := by
    by_cases hi : P i
    · simp only [show f i = Prod.snd from funext fun _ => ite_eq_left hi]
      exact measurePreserving_snd
    simp only [show f i = Prod.fst from funext fun _ => ite_eq_right hi]
    exact measurePreserving_fst
  exact (measurePreserving_pi _ _ hf).comp
    ((measurePreserving_arrowProdEquivProdArrow A A I (fun _ => μ) (fun _ => μ)).symm _)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {s L K : ℝ} {Y : Finset E} {F : Snapshot N V E → ℝ}

theorem refresh_preserving (G : Graph N V E) (s : ℝ) (e : E) :
    MeasurePreserving (fun p => refresh e p.1 p.2)
      ((free G s).prod (free G s)) (free G s) := by
  let μ := Moderate.Record.law G.H
  have : IsProbabilityMeasure μ := Moderate.Record.law_probability G.continuous_H
  have he := copy_preserving (Normal.gauss G.β 0) (fun i : Center E => i.1 = e)
  have hi := copy_preserving (gaussianReal 0 s.toNNReal) (fun j : Index E => j.1.1.1 = e)
  exact Projection.parallel
    (Projection.parallel (measurePreserving_fst (μ := μ) (ν := μ)) he) hi

omit [Fintype V] [Fintype E] in
theorem same_refresh (G : Graph N V E) (e : E) (x y : Snapshot N V E) :
    Same e (draw G (refresh e x y)) (draw G x) := by
  refine ⟨rfl, fun i hi => ?_, fun j hj => ?_⟩
  · simp only [draw, Graph.start, refresh, Pi.add_apply, ite_eq_right hi]
  simp only [draw, refresh, ite_eq_right hj]

omit [DecidableEq E] in
theorem center_preserving (G : Graph N V E) (s : ℝ) (i : Center E) :
    MeasurePreserving (fun x => x.1.2 i) (free G s) (Normal.gauss G.β 0) := by
  have := Moderate.Record.law_probability G.continuous_H
  exact (measurePreserving_eval (fun _ : Center E => Normal.gauss G.β 0) i).comp
    (measurePreserving_snd.comp measurePreserving_fst)

omit [DecidableEq E] in
theorem leaf_preserving (G : Graph N V E) (s : ℝ) (i : Branch E) :
    MeasurePreserving (fun x => point x.2 i) (free G s) (Normal.gauss s 0) := by
  have := Moderate.Record.law_probability G.continuous_H
  have hu := Convert.curry_preserving (Branch E) (Fin 2) (gaussianReal 0 s.toNNReal)
  have h := (Polar.planar_preserving s).comp
    ((measurePreserving_eval (fun _ : Branch E => Mesh.step (Fin 2) s) i).comp hu)
  exact h.comp measurePreserving_snd

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
