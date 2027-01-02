module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Cross
import Mathlib.Tactic.Linarith

/-! Enforce geometric separation only on the active annulus. Every cut used by the restricted primitive lies entirely in that annulus. -/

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

def limited {α : Type*} (f : α → α → Prop) (S : Finset α) (l j : α) :=
  l ∈ S → j ∈ S → f l j

theorem release {α : Type*} [DecidableEq α] {f : α → α → Prop} {S U A B : Finset α}
    (q : Valuation.Cut (limited f S) (· ⊆ S) U A B) :
    Valuation.Cut f (· ⊆ S) U A B :=
  ⟨q.valid,q.left,q.right,fun _ hl _ hj => q.apart _ hl _ hj
    (q.valid (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))
    (q.valid (Finset.mem_union_right _ hj))⟩

theorem Exact.gap (w : Exact u m D c b σ d h)
    (hn : Narrow b i o) (hd : Axis d) (ht : Resolves (envelope u) D T)
    (hf : Fine (tile (envelope u) D) (a/8/4)) (hm : 0 < m) (ha : a ≤ 2*m) :
    h.gap (limited (wide u a D) (J T)) := by
  intro l j he hl hj
  have hu : (h.label l:ℝ)+2 ≤ h.label j := by
    exact_mod_cast (show h.label l + 2 ≤ h.label j by omega)
  refine ⟨fun hij => ?_,fun z hz v hv => ?_⟩
  · subst j
    omega
  have vi := anchor_mem (mem_live.mp (alive hl))
  have vj := anchor_mem (mem_live.mp (alive hj))
  have hi := Cell.anchor_inside ht hl
  have hj' := Cell.anchor_inside ht hj
  have h₁ := (w.bounds hn.positive hn.small hm l).2
  have h₂ := (w.bounds hn.positive hn.small hm j).1
  rw [hn.actual hi hd] at h₁
  rw [hn.actual hj' hd] at h₂
  linarith only [hf l _ vi _ hz,hf j _ vj _ hv,ha,hm,mul_le_mul_of_nonneg_right hu hm.le,
    h₁,h₂,dist_triangle (move c b σ (Z j)) (move c b σ (Z l)) (axis c b d),
    direct hn hj' hi σ,dist_triangle (Z j) v (Z l),dist_triangle v z (Z l),
    dist_comm v z,dist_comm z (Z l)]

theorem far (hn : Narrow b i o) (ht : Resolves (envelope u) D T)
    (hf : Fine (tile (envelope u) D) (a/8/4)) (hm : 0 < m) (ha : a ≤ 2*m)
    (σ : Bool) : ∀ l j, (grid u m D c b σ).separated l j → limited (wide u a D) (J T) l j := by
  intro l j he hl hj
  have hh {d} (hd : Axis d) (hg : ¬(row u m D c b σ d).close l j) : wide u a D l j := by
    have h₀ := exact_row hn.positive hn.small hm u D c σ d
    have hw := h₀.gap hn hd ht hf hm ha
    rcases lt_or_ge ((row u m D c b σ d).label j + 1) ((row u m D c b σ d).label l) with h₁|h₁
    · exact (hw j l h₁ hj hl).flip
    exact hw l j (lt_of_not_ge fun h₂ => hg ⟨h₁,h₂⟩) hl hj
  by_contra hu
  exact he ⟨by_contra fun h => hu (hh (.inl rfl) h),
    by_contra fun h => hu (hh (.inr (.inl rfl)) h),
    by_contra fun h => hu (hh (.inr (.inr rfl)) h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
