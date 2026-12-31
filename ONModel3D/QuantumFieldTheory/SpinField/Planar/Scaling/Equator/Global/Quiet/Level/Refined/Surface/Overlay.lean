module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Exist
import Mathlib.Tactic.Linarith

/-! Include the two short arcs at every half-step rotation before
constructing the primitive. The finite cancellation and all the
endpoint readings can then use exactly the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface

open Set Metric Filter MeasureTheory
open Refined.Cell (envelope tile Fine Resolves)
open Refined.Reading (Mesh Detects value)
open Refined.Transverse (Circles)
open Refined.Section (Radials Bound)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x Ω : H}
    {E : Set ℂ} {κ a b r s : ℝ} {n : ℕ} {step v u : ℕ → ℝ}

open Refined.Reading (IsArc roll angle average arcMean)
open Physical (arc core hull)
open scoped Classical

open Refined.Reading (Labels overlay Covers Clear Stable Displays Ordinary)
open Refined.Refinement (Extends)
variable {K : Finset ℂ}

abbrev Index (n : ℕ) (a : ℝ) (K : Finset ℂ) := Labels n a K ⊕ Arm n

def list (κ : ℝ) (n : ℕ) (a : ℝ) (K : Finset ℂ) : Index n a K → Set ℂ :=
  Sum.elim (overlay n κ a K) (region κ)

theorem edges (hk : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (n : ℕ) (K : Finset ℂ) : ∀ i, Circles (frontier (list κ n a K i)) :=
  Refinement.combined (Reading.overlay_circles n hk ha K) (fun i => (arm_arc i).circles hk)

theorem extends_list (w : Seamless M) (hk : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (n : ℕ) (K : Finset ℂ) :
    Extends M (envelope κ) (overlay n κ a K) (list κ n a K) Sum.inl := by
  have he := Reading.chart w n hk ha K
  have hf : Cell.Chart M (envelope κ) (region (n := n) κ) := by
    refine ⟨w,isOpen_ball,isBounded_ball,?_,?_,?_⟩
    · exact fun i => (arm_arc i).family.nested.opened hk
    · exact fun i => ((arm_arc i).family.inside κ hk).trans (subset_closure.trans (Cell.hull_inside hk))
    exact fun i => ((arm_arc i).circles hk).seam w isClosed_frontier
  exact ⟨he,Refinement.joined he hf,fun _ => rfl⟩

theorem displays (w : Seamless M) (hk : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (n : ℕ) (K : Finset ℂ) : Displays κ n (list κ n a K) :=
  fun i => (extends_list w hk ha n K).resolves (Reading.display w n hk ha K i)

theorem resolves (w : Seamless M) (hk : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (he : endpoint κ n E) (K : Finset ℂ) : Resolves (envelope κ) (list κ n a K) E := by
  rcases he with rfl|rfl|⟨i,rfl⟩
  · exact (displays w hk ha n K).core
  · exact (displays w hk ha n K).hull
  exact (extends_list w hk ha n K).fine.resolves (.inr i)

theorem samples {g : Finset (Finset (Index n a K)) → ℝ}
    (m : Mesh M x Ω κ a (list κ n a K) g) (hK : Covers κ a K) (he : endpoint κ n E) :
    Sample M x Ω κ a E (Reading.value M x Ω κ a (list κ n a K) g E) := by
  have d := extends_list m.chart.net m.ratio m.step n K
  have h := Section.radial d.base m.ratio m.step
  exact ⟨Index n a K,inferInstance,inferInstance,_,_,m,edges m.ratio m.step n K,
    fun c hc k => d.resolves (h c hc k),d.finer (hK.fine n m.ratio),
    resolves m.chart.net m.ratio m.step he K,rfl⟩

variable [TopologicalSpace.SeparableSpace H]

theorem exists_mesh (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (hx : ‖x‖ = 1)
    (ho : Ordinary (placed (planeNet G.net) s) x G.vacuum κ)
    (hc : Clear n a) (hK : Covers κ a K) :
    ∃ g, Mesh (placed (planeNet G.net) s) x G.vacuum κ a (list κ n a K) g := by
  have d := extends_list (h.net.placed h.scale) hk hc.pos n K
  have hm := d.fine.actual hΩ ⟨0,mem_ball_self (Cell.chart_pos hk)⟩ h.scale h.net h.circles
  refine Reading.exists_mesh d.fine hk hc.pos hc.small (d.finer (hK.coarse n hk hc.pos)) hm hx ho ?_ ?_
  · exact Transverse.finite_of_geometry d.fine (Circles.ball 0 (Cell.chart_pos hk))
      (edges hk hc.pos n K) (by linarith only [hc.pos]) (d.finer (hK.fine n hk)) hx
      (Detects.placed h.actual h.scale (by linarith only [hc.pos]))
  exact Transverse.finite_of_geometry d.fine (Circles.ball 0 (Cell.chart_pos hk))
    (edges hk hc.pos n K) (by linarith only [hc.pos]) (d.finer (hK.fine n hk)) hΩ
    (Detects.placed h.vacuum h.scale (by linarith only [hc.pos]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface
