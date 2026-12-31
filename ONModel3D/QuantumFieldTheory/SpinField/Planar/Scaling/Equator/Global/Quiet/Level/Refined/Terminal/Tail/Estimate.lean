module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Sequence
import Mathlib.Tactic.Linarith

/-! Recover the estimate without any condition on the initial grid of either endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real MeasureTheory
open Refined.Surface (State Sample)
open Refined.Cell (envelope)
open Refined.Reading (Ordinary)
open Refined.Dyadic (step)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B h : ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H]

theorem sample (m : Ready G x s κ) (d : Cap.Window κ F) (e : Cap.Window κ E)
    (w : Cap.Window κ W) (ht : 0 < t) (hb : 24*step t k ≤ 1) :
    ∃ u v : ℕ → ℝ, ∀ i ≥ k, Joint P x G.vacuum κ (step t i) W F E (u i) (v i) := by
  have hh (i : ℕ) : ∃ u v : ℝ, k ≤ i → Joint P x G.vacuum κ (step t i) W F E u v := by
    by_cases hi : k ≤ i
    · obtain ⟨u,v,he⟩ := joint m.state m.vacuum m.ratio m.unit m.ordinary w d e
        (Dyadic.pos ht i) (by linarith only [hb,Bridge.decreasing ht hi])
      exact ⟨u,v,fun _ => he⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose u v h using hh
  exact ⟨u,v,h⟩

theorem estimate (m : Ready G x s κ) (w : Window C h R p κ)
    (hB : 0 < B) (hg : 0 < γ) (hF : Rim n C h F) (hE : Rim n C h E)
    (he : F ⊆ E) (hw : E ⊆ envelope κ) (hd : E \ F ⊆ closedBall p (R/20))
    (hc : ∀ a ∈ Ioc 0 R, Test P x G.vacuum n C B γ a)
    (hR : ((n:ℝ)+2+(n+2))*(C+12+2)*64*R^2 < 1/100) :
    |residual P x G.vacuum κ (ball p R) F E (read G x s κ F) (read G x s κ E)| ≤
      upper n B γ * R^γ * R := by
  have d : Cap.Window κ F := ⟨hF.opened,he.trans hw,hF.covers w.pos⟩
  have e : Cap.Window κ E := ⟨hE.opened,hw,hE.covers w.pos⟩
  obtain ⟨u,j,hu,⟨hv,hg'⟩,ha,hb,hy⟩ :=
    w.choose hF hE hc hR ((m.reads d).and (m.reads e))
  have hu' := zero_lt_one.trans hu.1
  obtain ⟨f,g,hj⟩ := sample m d e w.inside hu' (by linarith only [w.size.2,ha])
  refine bound m.state hu' hB hg ha hb he hd hF hE hy hj (hv hu f ?_) (hg' hu g ?_)
  · exact (eventually_ge_atTop j).mono fun i hi => (hj i hi).samples.1
  exact (eventually_ge_atTop j).mono fun i hi => (hj i hi).samples.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
