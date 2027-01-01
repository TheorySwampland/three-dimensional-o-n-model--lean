module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Earlier

/-! Run the physical exploration against the actual previously recorded shells. The terminal test can use fine descendants of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Bounded Ordered)
open Raw (Draw Evidence Weight)
open Experiment (Layout)
open Recovery.Letter (Word)
open Sensor (board)
open History (Stage Disclosure)
open March (Zone Inside Closed Legal)
open Shield.Lattice (Mesh Space)
open Delete (Neutral)
open scoped Classical ENNReal

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B} {σ : Sensor L}
    {s : List (Stage (Word B m × U))}
    {T : Type} [Fintype T] {q : T → Spot L s.length}
    {D : Frontier.Layout T} {P : Finset L.Index}
    {r₀ k : ℕ} {c R : ℝ} {M : Mesh T R k} {p : ScaleMap M c r₀}
    {Z : Zone M.balls} {θ r l : ℝ} {I O : Finset Site} {Q : Ports (L.State B U)}
    {u : Scope (board σ b)} {a : Draw L.region (L.State B U)}
    {g : Restricted q σ b Z D r l Q I O P}

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)} {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {Y C : Type} {f : L.State B U → Y} {a₀ : L.State B U → C}

set_option maxHeartbeats 1300000 in
theorem Earlier.screen (h : Earlier g u) (w : Room q M p D)
    (e : Priced q D d ξ K μ ν) (hc : Disclosure (b ∘ Prod.snd) s)
    (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (hq : ∀ i, (q i).Fits σ) (hn : Neutral P μ ξ K d) (ht : Q.Test I O f a₀ id) :
    Raw.Screen Z D r l (panel σ b s q) (probes σ b s q (reweight D μ ν)) μ
      (u.prior (.record f)) (.record f) a a θ (a₀ ∘ Prod.snd) := by
  obtain ⟨hr,ha,hv,hm⟩ := g.arrived _ _ _ ht
  refine Spot.screen hc hξ hk hq (fun i _ => e.initial i) (fun _ _ h => w.apart h)
    (u.more _) (M.spacing w.split _) (h.schedule hv).visit ?_
  intro k _ _ hp hl hh hi
  have hg := g.position.guard hl
  have hs := g.cut k hl hh hi
  refine Scope.unfreeze (N := station σ b s q) hξ hk hn hh (g.position.wall hl)
    ⟨hg.first,hg.bulk⟩ (h.cut k hl hh hi) g.uses hp
    (fun _ _ he => (hm k hl hh hi).cross hh he) ?_ ?_
    (fun _ _ => e.scalar _ _) g.single g.complete hr ha
  · exact fun _ _ he hx => (hs.swap ht hx he.2.symm).1
  exact fun _ _ he hx => (hs.swap ht hx he.2.symm).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot
end
