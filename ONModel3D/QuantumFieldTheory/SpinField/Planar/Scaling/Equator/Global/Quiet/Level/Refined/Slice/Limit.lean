module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Moving
import Mathlib.Tactic.Linarith

/-! Pass the exact finite measurement to the chosen spacing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {A B E F : Set ℂ} {κ a s : ℝ} {v : ℕ → ℝ}

open Refined.Cell (Resolves index algebra envelope)
open Refined.Reading (Mesh Inside ClosedPair value)
open Refined.Surface (State Sample Sequence)
open Refined.Valuation (observed four)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable [TopologicalSpace.SeparableSpace H]

open Refined.Dyadic (Decay step region)
local notation "P" => placed (planeNet G.net) s

theorem window (hk : κ ∈ Ioo (1:ℝ) 2) (he : IsOpen E) (hi : E ⊆ ball 0 2)
    (ha : Cap.Select.Aligned κ a E) : Cap.Window κ E :=
  ⟨he,hi.trans (ball_subset_ball (show 2 ≤ Cell.chartRadius κ by
    linarith only [Cell.chart_large hk])),circles ha⟩

theorem converge (h : State G x s) (hk : κ ∈ Ioo (1:ℝ) 2) (hd : Decay P x G.vacuum)
    (he : Cap.Window κ E) (ha : 0 < a) (ht : Cap.Select.Aligned κ a E)
    (hv : Sequence P x G.vacuum κ (step a) E v) :
    Tendsto (fun n => v n - Corner.Mix.reading (P E) x G.vacuum) atTop
      (𝓝 (Surface.one P x G.vacuum κ (step a) E - Corner.Mix.reading (P E) x G.vacuum)) := by
  obtain ⟨K,hK,hy⟩ := ht
  exact (Cap.converge h he (Dyadic.budget hd ha hk hK hy) hv).sub tendsto_const_nhds

theorem four_limit {z : ℝ × ℝ} {t : ℝ × ℝ → ℝ}
    (h : State G x (orbit z)) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (hz : z ∈ Loop.patch) (ho : Reading.Ordinary (Table.net G z) x G.vacuum (radius z))
    (hd : Decay (Table.net G z) x G.vacuum) (ht : 0 < t z)
    (he : IsOpen E) (hf : IsOpen F) (hs : E ∪ F ⊆ ball 0 2)
    (hc : ClosedPair (Table.net G z) (envelope (radius z)) E F)
    (hi : Inside (Table.net G z) (envelope (radius z)) x G.vacuum (ball 0 2))
    (hg : ∃ d : ℝ, 0 < d ∧ Cell.gap E F d) (hr : Readable (radius z) (t z) E F) :
    Four G x t z E F := by
  have hk := ratio_mem hz
  have h₁ := window hk he (subset_union_left.trans hs) hr.1
  have h₂ := window hk hf (subset_union_right.trans hs) hr.2.1
  have h₃ := window hk (he.inter hf) (inter_subset_left.trans (subset_union_left.trans hs)) hr.2.2.1
  have h₄ := window hk (he.union hf) hs hr.2.2.2
  obtain ⟨u,hu⟩ := sequence h hΩ hx hk ho h₁ h₂ hc
    (hi.mono (h.net.placed h.scale) hx hΩ hs) hg (Dyadic.tends ht)
  have h₁' := converge (v := fun n => u n E) h hk hd h₁ ht hr.1 (hu.mono fun _ hn => hn.2.1)
  have h₂' := converge (v := fun n => u n F) h hk hd h₂ ht hr.2.1 (hu.mono fun _ hn => hn.2.2.1)
  have h₃' := converge (v := fun n => u n (E ∩ F)) h hk hd h₃ ht hr.2.2.1
    (hu.mono fun _ hn => hn.2.2.2.1)
  have h₄' := converge (v := fun n => u n (E ∪ F)) h hk hd h₄ ht hr.2.2.2
    (hu.mono fun _ hn => hn.2.2.2.2)
  obtain ⟨n,hn⟩ := hu.exists
  refine ⟨hn.1.1,hn.1.2.1,?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (((h₁'.add h₂').sub h₄').sub h₃') tendsto_const_nhds
    (hu.mono fun _ hm => hm.1.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
