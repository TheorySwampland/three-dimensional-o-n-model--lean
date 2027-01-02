module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each nonconstant sublevel of the bounded reading has one circular boundary in the chart. The reflected sublevel excludes the closed disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

open Refined.Congruence (Drawn Layers Lines Footprint)
open Refined.Transverse (Circles)
open Refined.Cell (tile Fine anchor anchor_mem Resolves index wide)
open Refined.Valuation (Grid Strips)
open Refined.Refinement (live mem_live)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V : Set ℂ} {L : Set (ℂ × ℝ)} {m u : ℝ} {n k : ℕ}
    {h : Strips (Finset ι)} {p : Grid (Finset ι)} {l j : Finset ι}

local notation "Z" => anchor (tile (envelope u) D)
local notation "X" => live (envelope u) D
local notation "J" => index (envelope u) D

def layer (V : Set ℂ) (c : ℂ) (b : ℝ) (σ : Bool) (d : ℂ) (t : ℝ) :=
  V ∩ {z | label c b σ d z < t}

theorem low (ht : t ≤ lower b) (V : Set ℂ) (c d : ℂ) (σ : Bool) :
    layer V c b σ d t = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun _ h => (not_lt.mpr (ht.trans (le_max_left _ _))) h.2

theorem high (hb : 0 < b) (ht : upper b < t) (V : Set ℂ) (c d : ℂ) (σ : Bool) :
    layer V c b σ d t = V := by
  apply inter_eq_self_of_subset_left
  intro z _
  exact max_lt (lt_trans (by unfold lower upper; linarith only [hb]) ht)
    (lt_of_le_of_lt (min_le_left ..) ht)

def region (σ : Bool) (w : ℂ × ℝ) : Set ℂ :=
  if σ then (closure (ball w.1 w.2))ᶜ else ball w.1 w.2

theorem mid (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) (V : Set ℂ) (c : ℂ)
    (σ : Bool) : layer V c b σ d t = V ∩ region σ (frame c b σ d t) := by
  have hp : 0 < (frame c b σ d t).2 := by linarith only [radius hb hd ht c σ,positive hb ht]
  ext z
  change (z ∈ V ∧ label c b σ d z < t) ↔ (z ∈ V ∧ z ∈ region σ (frame c b σ d t))
  rw [level ht]
  cases σ
  · change (_ ∧ raw c b false d z < t) ↔ (_ ∧ z ∈ ball (axis c b d) t)
    simp [raw,move,mem_ball]
  change (_ ∧ raw c b true d z < t) ↔ (_ ∧ z ∈ (closure
    (ball (frame c b true d t).1 (frame c b true d t).2))ᶜ)
  rw [reflected hb hd ht,mem_compl_iff,
    closure_ball _ hp.ne',mem_closedBall,not_le]

theorem region_frontier {w : ℂ × ℝ} (hp : 0 < w.2) (σ : Bool) :
    frontier (region σ w) ⊆ sphere w.1 w.2 := by
  rw [← frontier_ball w.1 hp.ne']
  cases σ
  · exact Subset.rfl
  change frontier (closure (ball w.1 w.2))ᶜ ⊆ _
  rw [frontier_compl]
  exact frontier_closure_subset

theorem opened (w : ℂ × ℝ) (σ : Bool) : IsOpen (region σ w) := by
  cases σ
  · exact isOpen_ball
  exact isClosed_closure.isOpen_compl

theorem window (hu : u ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hd : Axis d)
    (c : ℂ) (σ : Bool) (t : ℝ) : Cap.Window u (layer (envelope u) c b σ d t) := by
  have hv := Circles.ball 0 (Cell.chart_pos hu)
  rcases le_or_gt t (lower b) with hl|hl
  · rw [low hl]
    exact ⟨isOpen_empty,empty_subset _,by simpa using Circles.empty⟩
  rcases lt_or_ge (upper b) t with hr|hr
  · rw [high hb hr]
    exact ⟨isOpen_ball,Subset.rfl,hv⟩
  have ht : t ∈ band b := ⟨hl,hr⟩
  have hp : 0 < (frame c b σ d t).2 := by linarith only [radius hb hd ht c σ,positive hb ht]
  rw [mid hb hd ht]
  exact ⟨isOpen_ball.inter (opened _ _),inter_subset_left,
    hv.frontier_inter ((Circles.sphere _ hp).mono (region_frontier hp σ))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
