module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Exchange

/-! Use the confined census both for the discounted crossing and for the mass of its finite list of possible first alarms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory StatisticalMechanics
open March (Zone Band Crossing Visit)
open Frontier (Bounded Batch alarm)
open Shield.Tree (Balls Grid Density expense roots)
open Sweep (Rate Census)
open Ledger (Register Stamp)
open scoped Classical

variable {T E W U : Type} [Fintype T] [MetricSpace E] {B : Balls T E} {G : Grid E}
    {Z : Zone B} {L : Frontier.Layout T} {m n h : ℕ} {M D ρ α θ q R r l ε : ℝ}
    [DecidableEq U] {H : ℕ → Stamp E U}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {P : Panel T W} {V : T → Probe Λ W} {w : Weight Λ W}
    {X : Draw Λ W → ℝ} {D₀ F : Evidence W}

abbrev list (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) := census c b hr (March.Crossing Z l L)

def warning (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (V : T → Probe Λ W) :=
  alarm (list c b hr).lists (hits V θ)

theorem inspect (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r))
    (he : expense G R r α h ≤ ε)
    (hj : ∀ i, Bounded ((V i).hit θ)) (hd : F.Adds D₀)
    (hf : Bounded X) (ht : ∀ x, Screen Z L R l P V w D₀ F x x θ X) :
    Route w D₀ F X (warning c b hr V) ε := by
  refine route (list c b hr) c.rate hj he hd hf (fun _ _ h => h) fun x => ?_
  exact ((ht x).history c.rate.threshold hj).crossing b hg c.count hx G

theorem registered (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) {S : Finset T} (hs : S ∈ (list c b hr).lists) :
    Batch L 0 S ∧ h+1 ≤ S.card ∧ (∀ i ∈ S, Visit Z l i) ∧
    ∃ u ∈ roots G B m (n+1) Z.z R r h, S ⊆ u.high := by
  obtain ⟨u,hu,⟨h₁,h₂⟩,hb⟩ := Sweep.mem_choices.mp hs
  refine ⟨hb.1,?_,hb.2,u,hu,h₁⟩
  rw [h₂]
  exact Ledger.mass (G := G) (B := B) (m := m) (n := n+1)
    (z := Z.z) (R := R) (r := r) (h := h) hu b.radius

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
