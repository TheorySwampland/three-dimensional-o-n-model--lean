module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Apply

/-! All candidates for this warning are observed from their own walls. Nothing in the interior of the next ball is needed to retain it. -/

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

theorem keep_warning (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (he : ∀ i, Visit Z l i → (V i).wall.Adds D₀) :
    Recorded D₀ (warning c b hr V) := by
  let C := (list c b hr).lists
  let B₀ := hits V θ
  have ht (x y) (h : D₀.same x y) : x ∈ Frontier.triggered C B₀ → y ∈ Frontier.triggered C B₀ := by
    intro hx
    obtain ⟨S,hS,ha⟩ := Frontier.mem_triggered.mp hx
    refine Frontier.mem_triggered.mpr ⟨S,hS,fun i hi => ?_⟩
    have hp := (registered c b hr hS).2.2.1 i hi
    exact (((V i).hit_eq θ ((he i hp).same h)).symm.trans (ha i hi))
  intro x y hxy
  have hh : x ∈ Frontier.triggered C B₀ ↔ y ∈ Frontier.triggered C B₀ :=
    ⟨ht x y hxy,ht y x hxy.symm⟩
  change alarm C B₀ x = alarm C B₀ y
  simp only [alarm,Set.indicator,hh]

theorem warning_mass [IsProbabilityMeasure w.law]
    (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hj : ∀ i, Bounded ((V i).hit θ))
    (hs : ∀ I, Batch L 0 I → h+1 ≤ I.card → (∀ i ∈ I, Visit Z l i) →
      (∃ u ∈ roots G B m (n+1) Z.z R r h, I ⊆ u.high) →
        Frontier.moment w.law (hits V θ) I ≤ q^I.card) :
    (∫ x, warning c b hr V x ∂w.law) ≤ expense G R r α h := by
  refine (Frontier.alarm_mean (J := hits V θ) hj (list c b hr).lists).trans
    ((sum_le_sum ?_).trans ((list c b hr).sum c.rate))
  intro S hS
  obtain ⟨h₁,h₂,h₃,h₄⟩ := registered c b hr hS
  exact hs S h₁ h₂ h₃ h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
