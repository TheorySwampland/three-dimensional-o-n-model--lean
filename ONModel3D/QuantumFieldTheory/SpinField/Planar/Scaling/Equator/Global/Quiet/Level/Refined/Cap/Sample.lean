module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Overlay
import Mathlib.Tactic.Linarith

/-! Every circular window inside the chart has genuine measurements
on any prescribed sequence of fine grids. A summable comparison
budget identifies the value independently of all auxiliary cuts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric Filter
open Refined.Cell (envelope tile Resolves)
open Refined.Reading (Ordinary)
open Refined.Transverse (Circles)
open Refined.Surface (Sample Sequence State one)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {E : Set ℂ} {κ a s : ℝ} {step v : ℕ → ℝ}

structure Window (κ : ℝ) (E : Set ℂ) : Prop where
  open_set : IsOpen E
  inside : E ⊆ envelope κ
  circles : Circles (frontier E)

theorem Window.arc (hk : κ ∈ Ioo (1:ℝ) 2) (a b : ℝ) : Window κ (Physical.arc a b κ) :=
  ⟨(Cell.Family.arc a b).nested.opened hk,
    ((Cell.Family.arc a b).inside κ hk).trans (subset_closure.trans (Cell.hull_inside hk)),
    (show Reading.IsArc (Physical.arc a b) from ⟨_,_,rfl⟩).circles hk⟩

theorem Window.hull (hk : κ ∈ Ioo (1:ℝ) 2) : Window κ (Physical.hull κ) :=
  ⟨isOpen_ball,subset_closure.trans (Cell.hull_inside hk),Circles.ball _ (Physical.hull_pos hk)⟩

theorem Window.core (hk : κ ∈ Ioo (1:ℝ) 2) : Window κ (Physical.core κ) :=
  ⟨isOpen_ball,subset_closure.trans ((Physical.core_inside hk).trans (Window.hull hk).inside),
    Circles.ball _ (Physical.core_pos hk)⟩

variable [TopologicalSpace.SeparableSpace H]
local notation "P" => placed (planeNet G.net) s

theorem samples (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ)
    (he : Window κ E) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ y, Sample P x G.vacuum κ a E y := by
  let D : Unit → Set ℂ := fun _ => E
  have hw := h.net.placed h.scale
  have c : Cell.Chart P (envelope κ) D :=
    ⟨hw,isOpen_ball,isBounded_ball,fun _ => he.open_set,fun _ => he.inside,
      fun _ => he.circles.seam hw isClosed_frontier⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/24)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha hb
  obtain ⟨K,g,hg⟩ := build h hΩ hk hx ho ha (by linarith only [hb]) c (fun _ => he.circles)
  exact ⟨_,hg.sample (hg.chart.resolves (.inr ()))⟩

theorem sequence (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ)
    (he : Window κ E) (ht : Tendsto step atTop (𝓝[>] 0)) :
    ∃ v, Sequence P x G.vacuum κ step E v := by
  let v n := if hv : ∃ y, Sample P x G.vacuum κ (step n) E y then hv.choose else 0
  refine ⟨v,?_⟩
  filter_upwards [ht.eventually (samples h hΩ hk hx ho he)] with n hn
  unfold v
  rw [dite_eq_left hn]
  exact hn.choose_spec

theorem converge (h : State G x s) (he : Window κ E)
    (hb : Surface.Budget P x G.vacuum κ step E)
    (hv : Sequence P x G.vacuum κ step E v) :
    Tendsto v atTop (𝓝 (one P x G.vacuum κ step E)) := by
  obtain ⟨l,hl⟩ := Surface.limit h he.circles hb hv
  have hm : ∃ y, ∃ u, Sequence P x G.vacuum κ step E u ∧ Tendsto u atTop (𝓝 y) :=
    ⟨l,v,hv,hl⟩
  rw [one,dite_eq_left hm]
  obtain ⟨u,hu,ht⟩ := hm.choose_spec
  exact Surface.agree h he.circles hb hu hv ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
