module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Truncation gives the same terminal index on both charts. All labels, including those near the pole, come from the indicated sublevels. -/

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

def row (u m : ℝ) (D : ι → Set ℂ) (c : ℂ) (b : ℝ) (σ : Bool) (d : ℂ) :
    Strips (Finset ι) where
  last := ⌊upper b/m⌋₊
  label l := min ⌊label c b σ d (anchor (tile (envelope u) D) l)/m⌋₊ ⌊upper b/m⌋₊
  bounded _ := min_le_right ..

def grid (u m : ℝ) (D : ι → Set ℂ) (c : ℂ) (b : ℝ) (σ : Bool) : Grid (Finset ι) :=
  ⟨row u m D c b σ 0,row u m D c b σ 6,row u m D c b σ (6*Complex.I)⟩

def Exact (u m : ℝ) (D : ι → Set ℂ) (c : ℂ) (b : ℝ) (σ : Bool) (d : ℂ)
    (h : Strips (Finset ι)) : Prop :=
  ∀ l, h.label l = ⌊label c b σ d (anchor (tile (envelope u) D) l)/m⌋₊

omit [Fintype ι] in
theorem exact_row (hb : 0 < b) (_hl : b < 2) (hm : 0 < m)
    (u : ℝ) (D : ι → Set ℂ) (c : ℂ) (σ : Bool) (d : ℂ) :
    Exact u m D c b σ d (row u m D c b σ d) := by
  intro l
  apply min_eq_left
  have hh : lower b ≤ upper b := by unfold lower upper; linarith only [hb]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (max_le hh (min_le_left ..)) hm.le)

namespace Exact

variable (w : Exact u m D c b σ d h)
include w

omit [Fintype ι] in
theorem bounds (hb : 0 < b) (hl : b < 2) (hm : 0 < m) (l : Finset ι) :
    (h.label l:ℝ)*m ≤ label c b σ d (Z l) ∧
      label c b σ d (Z l) < ((h.label l:ℝ)+1)*m := by
  rw [w l]
  exact ⟨(le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (label_range hb hl ..).1 hm.le)),
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)⟩

omit [Fintype ι] in
theorem close (hb : 0 < b) (hl : b < 2) (hm : 0 < m) (he : h.close l j) :
    |label c b σ d (Z l) - label c b σ d (Z j)| ≤ 2*m := by
  have hu : (h.label l:ℝ) ≤ h.label j + (1:ℝ) := by exact_mod_cast he.1
  have hv : (h.label j:ℝ) ≤ h.label l + (1:ℝ) := by exact_mod_cast he.2
  obtain ⟨h₁,h₂⟩ := w.bounds hb hl hm l
  obtain ⟨h₃,h₄⟩ := w.bounds hb hl hm j
  exact abs_le.mpr ⟨by linarith only [h₄,h₁,mul_le_mul_of_nonneg_right hv hm.le],
    by linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hu hm.le]⟩

theorem mark (hb : 0 < b) (hl : b < 2) (hm : 0 < m)
    (q : Resolves (envelope u) D (layer (envelope u) c b σ d (k*m))) :
    Section.Mark (envelope u) D (h.below k Finset.univ)
      (layer (envelope u) c b σ d (k*m)) := by
  refine ⟨q,fun l hv => ?_⟩
  have hz := anchor_mem (mem_live.mp hv)
  rw [q.mem hz,Strips.below,Finset.mem_filter,w l]
  simp only [Finset.mem_univ,true_and,layer,Set.mem_inter_iff,hz.1,Set.mem_ofPred_eq,
    Nat.floor_lt (div_nonneg (label_range hb hl c d (Z l) σ).1 hm.le),div_lt_iff₀ hm]

end Exact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
