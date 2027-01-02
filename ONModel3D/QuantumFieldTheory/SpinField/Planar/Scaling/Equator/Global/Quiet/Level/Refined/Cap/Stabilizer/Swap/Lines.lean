module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The label strips on either side are measurable on the common mesh and use at most one extra supporting circle per sublevel. -/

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

def Rays (V : Set ℂ) (D : ι → Set ℂ) (c : ℂ) (b : ℝ) (σ : Bool) (m : ℝ) :=
  ∀ d, Axis d → ∀ k : ℕ, Resolves V D (layer V c b σ d (k*m))

theorem trace (hv : Drawn L n V) {w : ℂ × ℝ} (hw : w ∈ L) (hp : 0 < w.2)
    (σ : Bool) : Drawn L (n+1) (V ∩ region σ w) := by
  have hh : Drawn L 1 (region σ w) := by
    refine ⟨{w},by simp,fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hw,?_⟩
    exact fun _ hz => mem_iUnion₂.mpr ⟨w,Finset.mem_singleton_self _,region_frontier hp σ hz⟩
  exact hv.combine hh ((frontier_inter_subset ..).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem lines (hb : 0 < b) (hl : b < 2) (hm : 0 < m)
    (w : Rays (envelope u) D c b σ m) (hv : Drawn L n (envelope u))
    (hi : drawn c b σ m ⊆ L) : Lines (envelope u) D L (n+1) (grid u m D c b σ) := by
  have hh (d : ℂ) (hd : Axis d) :
      Layers (envelope u) D L (n+1) (row u m D c b σ d) := by
    intro k
    have he := exact_row hb hl hm u D c σ d
    refine ⟨_,he.mark hb hl hm (w d hd k),?_⟩
    rcases le_or_gt ((k:ℝ)*m) (lower b) with h|h
    · rw [low h]
      exact ⟨∅,by simp,by simp,by simp⟩
    rcases lt_or_ge (upper b) ((k:ℝ)*m) with hr|hr
    · rw [high hb hr]
      obtain ⟨I,h₁,h₂⟩ := hv
      exact ⟨I,h₁.trans (Nat.le_succ _),h₂⟩
    have ht : (k:ℝ)*m ∈ band b := ⟨h,hr⟩
    have hp := positive hb ht
    have hk : 0 < k := Nat.pos_of_ne_zero fun h₀ => by simp [h₀] at hp
    rw [mid hb hd ht]
    exact trace hv (w := frame c b σ d (k*m)) (hi ⟨d,hd,k,hk,ht,rfl⟩)
      (by linarith only [radius hb hd ht c σ,hp]) σ
  exact ⟨hh _ (.inl rfl),hh _ (.inr (.inl rfl)),hh _ (.inr (.inr rfl))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
