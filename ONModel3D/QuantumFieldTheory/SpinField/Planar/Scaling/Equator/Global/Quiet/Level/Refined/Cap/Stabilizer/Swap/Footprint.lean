module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Guard
import Mathlib.Tactic.Linarith

/-! Locality in the reflected grid follows from three distance estimates and the distortion bound in both directions on the symmetric annulus. -/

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

omit [Fintype ι] in
theorem Exact.near (w : Exact u m D c b σ d h)
    (hn : Narrow b i o) (hd : Axis d) (hm : 0 < m) (hl : Z l ∈ T) (hj : Z j ∈ T)
    (he : dist (move c b σ (Z l)) (move c b σ (Z j)) ≤ 82*m) :
    h.label j ≤ h.label l+100 ∧ h.label l ≤ h.label j+100 := by
  obtain ⟨h₁,h₂⟩ := w.bounds hn.positive hn.small hm l
  obtain ⟨h₃,h₄⟩ := w.bounds hn.positive hn.small hm j
  rw [hn.actual hl hd] at h₁ h₂
  rw [hn.actual hj hd] at h₃ h₄
  have hu : (h.label l:ℝ) ≤ h.label j + (100:ℝ) := by
    apply (mul_le_mul_iff_left₀ hm).mp
    linarith only [hm,h₁,h₄,he,
      dist_triangle (move c b σ (Z l)) (move c b σ (Z j)) (axis c b d)]
  have hv : (h.label j:ℝ) ≤ h.label l + (100:ℝ) := by
    apply (mul_le_mul_iff_left₀ hm).mp
    linarith only [hm,h₃,h₂,he,
      dist_triangle (move c b σ (Z j)) (move c b σ (Z l)) (axis c b d),
      dist_comm (move c b σ (Z j)) (move c b σ (Z l))]
  exact ⟨by exact_mod_cast hv,by exact_mod_cast hu⟩

theorem footprint (hn : Narrow b i o) (ht : Resolves (envelope u) D T)
    (hs : 0 < s) (hm : m ∈ Icc s (2*s)) (σ : Bool) :
    Footprint (grid u m D c b σ) Z (J T) s := by
  have hp := hs.trans_le hm.1
  have hw := exact_row hn.positive hn.small hp u D c σ
  refine ⟨hs,?_,?_⟩
  · intro l hl j hj he
    unfold Grid.separated at he
    have hh := of_not_not he
    have hz := Cell.anchor_inside ht hl
    have hv := Cell.anchor_inside ht hj
    have h₀ {d} (hd : Axis d) (hr : (row u m D c b σ d).close l j) :
        |dist (move c b σ (Z l)) (axis c b d)-dist (move c b σ (Z j)) (axis c b d)| ≤ 4*s := by
      have hq := (hw d).close hn.positive hn.small hp hr
      rw [hn.actual hz hd,hn.actual hv hd] at hq
      linarith only [hq,hm.2]
    have h₁ := coordinates hn (hn.moved hz σ) (hn.moved hv σ) hs
      (h₀ (.inl rfl) hh.1) (h₀ (.inr (.inl rfl)) hh.2.1) (h₀ (.inr (.inr rfl)) hh.2.2)
    linarith only [hs,undo hn hz hv σ,h₁]
  intro l hl j hj hd
  have hz := Cell.anchor_inside ht hl
  have hv := Cell.anchor_inside ht hj
  have he : dist (move c b σ (Z l)) (move c b σ (Z j)) ≤ 82*m := by
    linarith only [direct hn hz hv σ,hd,hm.1,hs]
  exact ⟨(hw _).near hn (.inl rfl) hp hz hv he,
    (hw _).near hn (.inr (.inl rfl)) hp hz hv he,
    (hw _).near hn (.inr (.inr rfl)) hp hz hv he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
