module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Make
import Mathlib.Tactic.Linarith

/-! Evaluate a weighted difference by testing the same joined
mesh for every paired state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}
    {f : β → Finset (Finset ι) → ℝ} {g : β → Finset (Finset κ) → ℝ}

local notation "P" => placed (planeNet G.net) s

theorem price [Nonempty β] [TopologicalSpace.SeparableSpace H]
    {i : Cyclic B G.vacuum} {j : Cyclic B.commutant G.vacuum}
    (h : State G y s) (m : ∀ k, Measurement P (x k) G.vacuum u a E T D (f k))
    (n : ∀ k, Measurement P (x k) G.vacuum u b E T L (g k))
    (hd : Read.Dyadic.Detects P G.vacuum) (hi : P T ≤ B)
    (hm : ∀ p ∈ T, P (ball p (2*min (a/8) (b/8))) ≤ B)
    (hp : ∀ k, Quarter.Pairs i j (x k) (z k) 1)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hl : Refinement.Length E C) (hr : 0 ≤ r)
    (hc : Signal.Rate c P x G.vacuum (envelope u) E T a b r) :
    |(∑ k, c k * Window.read u a E D (f k)) - ∑ k, c k * Window.read u b E L (g k)| *
      min a b ≤ C * Boundary.multiplier 40 40 * r := by
  obtain ⟨k⟩ := ‹Nonempty β›
  have w := joined (m k).chart (n k).chart
  have h₁ : Refinement.Extends P (envelope u) D (Sum.elim D L) Sum.inl :=
    ⟨(m k).chart,w,fun _ => rfl⟩
  have hn := Cell.chart_pos (m k).ratio
  have ht := w.actual (m k).tested.base.vacuum.unit ⟨0,mem_ball_self hn⟩ h.scale h.net h.circles
  have hv : 0 < min (a/8) (b/8) := lt_min (by linarith only [(m k).step]) (by linarith only [(n k).step])
  choose l h₂ h₃ using fun j => Match.make w ht (Circles.ball 0 hn)
    (combined (m k).circles (n k).circles) (h₁.resolves (m k).belt)
    hv (joined_fine (m k).chart (n k).chart (m k).tiles (n k).tiles) hd hm hi
    (m j).tested.unit (hp j)
  have he := compare (fun k => (m k).toPanel) (fun k => (n k).toPanel) ha hb hl hr hc h₂ h₃
  unfold Window.read at he ⊢
  rwa [scaled,scaled] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
