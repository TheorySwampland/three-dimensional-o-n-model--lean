module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Formula

/-! The limiting value of a region does not depend on which
angular reading contains it. The set of regions needed for all
angular resolutions consists of two caps and countably many
rotated short arcs. -/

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

def length (n : ℕ) (b : Bool) : ℝ := if b then 2*Loop.arc n else Loop.arc n

abbrev Arm (n : ℕ) := Fin (32*n) × Bool

def region (κ : ℝ) (i : Arm n) : Set ℂ := roll (angle n i.1.val) (arc 0 (length n i.2) κ)

def endpoint (κ : ℝ) (n : ℕ) (E : Set ℂ) : Prop :=
  E = core κ ∨ E = hull κ ∨ ∃ i : Arm n, E = region κ i

theorem arm_arc (i : Arm n) : IsArc (fun κ => region κ i) :=
  (show IsArc (arc 0 (length n i.2)) from ⟨_,_,rfl⟩).rolled _

theorem endpoint.circles (h : endpoint κ n E) (hk : κ ∈ Ioo (1:ℝ) 2) :
    Circles (frontier E) := by
  rcases h with rfl|rfl|⟨i,rfl⟩
  · exact Circles.ball _ (Physical.core_pos hk)
  · exact Circles.ball _ (Physical.hull_pos hk)
  exact (arm_arc i).circles hk

theorem countable (κ : ℝ) : Set.Countable {E | ∃ n : ℕ, endpoint κ n E} := by
  have hc : (Set.range fun i : Σ n, Arm n => region κ i.2).Countable := countable_range _
  refine ((countable_singleton (core κ)).union ((countable_singleton (hull κ)).union hc)).mono ?_
  rintro E ⟨n,h|h|⟨i,rfl⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr ⟨⟨n,i⟩,rfl⟩)

def Regular (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ) : Prop :=
  Tendsto step atTop (𝓝[>] 0) ∧
    ∀ n : ℕ, 0 < n → ∀ E, endpoint κ n E → Budget M x Ω κ step E

def one (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ) (E : Set ℂ) :=
  if h : ∃ y, ∃ v, Sequence M x Ω κ step E v ∧ Tendsto v atTop (𝓝 y) then h.choose else 0

variable [TopologicalSpace.SeparableSpace H]
local notation "P" => placed (planeNet G.net) s

theorem converge (h : State G x s) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hr : Regular P x G.vacuum κ step) (hn : 0 < n) (he : endpoint κ n E)
    (hv : Sequence P x G.vacuum κ step E v) :
    Tendsto v atTop (𝓝 (one P x G.vacuum κ step E)) := by
  have hc := he.circles hk
  have hb := hr.2 n hn E he
  obtain ⟨l,hl⟩ := limit h hc hb hv
  have hm : ∃ y, ∃ u, Sequence P x G.vacuum κ step E u ∧ Tendsto u atTop (𝓝 y) := ⟨l,v,hv,hl⟩
  rw [one,dite_eq_left hm]
  obtain ⟨u,hu,ht⟩ := hm.choose_spec
  exact agree h hc hb hu hv ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface
