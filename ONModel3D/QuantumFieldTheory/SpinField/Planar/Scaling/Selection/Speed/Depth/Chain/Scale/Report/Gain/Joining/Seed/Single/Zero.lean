module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Initial
import Mathlib.Tactic.Linarith

/-! A pre-read tile cannot witness a positive variation. Both
posteriors support exactly its recorded value, pointwise on every
permitted history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {w : Weight L.region (L.State B U)} {θ : ℝ}

theorem zero (q : Spot L s.length) (hq : q.home ∈ q.past) (hθ : 0 < θ)
    (x : Draw L.region (L.State B U)) :
    (q.probe σ b s w).hit θ x = 0 := by
  let P := q.probe σ b s w
  by_contra hn
  obtain ⟨f,_,hf,he⟩ := P.read.marked (P := w.posterior P.wall) (Q := w.posterior P.known)
    (θ := θ) x hn
  have hm (D : Evidence (L.State B U)) (h : P.known.Adds D) :
      (∫ y, f y ∂w.posterior D x) = f x := by
    have hs : f =ᵐ[w.posterior D x] fun _ => f x := by
      filter_upwards [w.stay D x] with y hy
      have ha := h.same hy.symm
      exact hf _ _ (Evidence.view_eq.mpr (Evidence.same_join.mpr
        ⟨ha,(q.remembers σ b hq).same ha⟩))
    rw [integral_congr_ae hs,integral_const,probReal_univ,one_smul]
  rw [hm P.wall (Evidence.left _ _),hm P.known ⟨Subset.rfl,fun _ _ h => h⟩] at he
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
