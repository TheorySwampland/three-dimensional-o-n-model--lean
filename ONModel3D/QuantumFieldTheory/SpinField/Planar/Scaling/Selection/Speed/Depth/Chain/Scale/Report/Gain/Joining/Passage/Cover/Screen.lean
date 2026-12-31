module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Closure

/-! Mixed masks on each private disclosure. Earlier disclosures
are retained on every site, and the chosen stage is also retained
at each fine site of the mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Filter Reference
open History (Stage)
open Growth.Private (Frame Aligned band_limit)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (group)
open Carrier.Balance (blockTable)
open Carrier.Contact (Words)
open Joining.Projection (historyLaw costAt deep_limit)
open UniqueCFT.Report (Law)
open scoped Topology
open scoped Classical

variable {X : Type} {S V : Finset Site}

def selected (s : Stage X) (S : Finset Site) (j : Site) (x y : X) : Prop :=
  s.before x y ∧ (j ∈ S → s.read x y)

def slots (V : Finset Site) (s : Stage X) (S : Finset Site) : Ports (Trace.Pattern X V) where
  all j x y := ∀ h : j ∈ V, x ⟨j,h⟩ = y ⟨j,h⟩
  visible j x y := ∀ h : j ∈ V, selected s S j (x ⟨j,h⟩) (y ⟨j,h⟩)
  kept j x y := ∀ h : j ∈ V, selected s S j (x ⟨j,h⟩) (y ⟨j,h⟩)

variable {B U : Type} [Fintype B] [Fintype U] {m L₀ : ℕ} {d E : ℝ}
    {e : Growth.Experiment B m}

def ports (v : Frame e B U m) (a : Stage (Word B m × U)) (S : Finset Site) : Ports e.State where
  all j x y := v.cell j x = v.cell j y
  visible j x y := selected a S j (v.cell j x) (v.cell j y)
  kept j x y := selected a S j (v.cell j x) (v.cell j y)

variable {ι : Type} {l : Filter ι} {E₀ : ι → Growth.Experiment B m}
    {v : ∀ j, Frame (E₀ j) B U m} {s : List (Stage (Word B m × U))}

def Screen (l : Filter ι) (v : ∀ j, Frame (E₀ j) B U m)
    (s : List (Stage (Word B m × U))) (L₀ : ℕ) (d E : ℝ) : Prop :=
  ∀ a ∈ s, ∀ S i w n, 3*w ≤ 2*n → 4 ≤ n → L₀ ≤ n →
    ∀ᶠ z in l, Deep (E₀ z).mass (ports (v z) a S) i w n (costAt d E n)

def Inside (s : List (Stage X)) (L₀ : ℕ) (d E : ℝ) [Fintype X]
    (V : Finset Site) (p : Trace.Pattern X V → ℝ) : Prop :=
  ∀ a ∈ s, ∀ S i w n, 3*w ≤ 2*n → 4 ≤ n → L₀ ≤ n → Trace.window n i ⊆ V →
    Deep p (slots V a S) i w n (costAt d E n)

variable [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters B} {hp : ∀ S y, 0 < entries p S y} {K : Word B m → Law U}

theorem Screen.history [l.NeBot] (h : Screen l v s L₀ d E)
    (ha : Aligned l v hp K) (N : ℕ) :
    Inside s L₀ d E (box N) (historyLaw hp K N).mass := by
  intro a hx S i w n hw hn hl hN
  refine band_limit (ha.history N) ?_
  filter_upwards [h a hx S i w n hw hn hl] with z hz
  exact ⟨_,hz,fun x y he j hj _ => he j hj,
    fun x y he j hj => he j hj (hN (mem_sdiff.mp hj).1),
    fun x y he j hj _ => he j hj,fun x y he j hj _ => he j hj⟩

variable {J : Filter ι} {q : ι → Letters B} {H : ι → Word B m → Law U}
    {hq : ∀ i S y, 0 < entries (q i) S y}

theorem limit [J.NeBot] (hw : Words J q p)
    (hk : ∀ w u, Tendsto (fun i => (H i w).mass u) J (𝓝 ((K w).mass u)))
    (h : ∀ᶠ i in J, ∀ N, Inside s L₀ d E (box N) (historyLaw (hq i) (H i) N).mass)
    (N : ℕ) : Inside s L₀ d E (box N) (historyLaw hp K N).mass := by
  intro a hx S i w n hu hn hl hN
  refine deep_limit (P := fun j => historyLaw (hq j) (H j) N) ?_
    (h.mono fun _ hj => hj N a hx S i w n hu hn hl hN)
  exact History.tape_limit (P := fun j => blockTable (q j) (hq j) m N)
    (Q := blockTable p hp m N) (fun y => hw _ ((group B N m).symm y)) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
