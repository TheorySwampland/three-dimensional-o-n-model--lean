module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Radial
import Mathlib.Tactic.Linarith

/-! All live indices of any crossing window already lie in the annulus. Consequently restricting the primitive introduces no extra circle into its cost. -/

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

open Refined.Boundary (keep crosses)

local notation "E" => ball c b

def Active (p : Grid (Finset ι)) (V : Set ℂ) (D : ι → Set ℂ) (A B : Set ℂ) :=
  ∀ e, crosses p (index V D A) (index V D B) e →
    ∀ S, keep p e S ∩ live V D ⊆ index V D B

theorem active (he : Resolves (envelope u) D E)
    (h : ∀ l ∈ J T, Z l ∈ E → ∀ j ∈ J T, Z j ∉ E →
      ∀ k, ¬p.separated k l → ¬p.separated k j → k ∈ X → Z k ∈ T) :
    Active p (envelope u) D E T := by
  intro e hc S
  obtain ⟨⟨l,hl⟩,⟨j,hj⟩⟩ := hc
  obtain ⟨hl,hl'⟩ := Finset.mem_inter.mp hl
  obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
  have hx := Cell.anchor_inside he (Boundary.keep_subset _ _ _ hl)
  have hy := mt (he.mem (anchor_mem (mem_live.mp (alive hj')))).mpr
    (Finset.mem_compl.mp (Boundary.keep_subset _ _ _ hj))
  intro k hk
  obtain ⟨hk,hk'⟩ := Finset.mem_inter.mp hk
  exact Cell.mem_index.mpr ⟨_,anchor_mem (mem_live.mp hk'),h l hl' hx j hj' hy _ (Boundary.close hk hl) (Boundary.close hk hj) hk'⟩

theorem first_active (he : Resolves (envelope u) D E)
    (ha : Clear b i o s) (hp : Footprint p Z X s) : Active p (envelope u) D E T := by
  apply active he
  intro l hl' hx j hj' hy k h₁ h₂ hk'
  have hg := Margin.annulus (s := 2*s) c (by linarith only [ha.left] : 18*(2*s) < b-i)
    (by linarith only [ha.right] : 18*(2*s) < o-b)
  exact hg _ hx _ hy _
    (by linarith only [hp.close _ hk' _ (alive hl') h₁])
    (by linarith only [hp.close _ hk' _ (alive hj') h₂])

theorem second_active (hn : Narrow b i o) (he : Resolves (envelope u) D E)
    (ht : Resolves (envelope u) D T) (hs : 0 < s) (hm : m ∈ Icc s (2*s))
    (ha : Clear b i o s) (σ : Bool) :
    Active (grid u m D c b σ) (envelope u) D E T := by
  have hm' := hs.trans_le hm.1
  have w := exact_row hn.positive hn.small hm' u D c σ 0
  apply active he
  intro l hl hx j hj hy k h₁ h₂ _
  unfold Grid.separated at h₁ h₂
  exact inset (σ := σ) hn ha (Cell.anchor_inside ht hl) (Cell.anchor_inside ht hj) hx hy
    (by linarith only [w.close hn.positive hn.small hm' (of_not_not h₁).1,hm.2])
    (by linarith only [w.close hn.positive hn.small hm' (of_not_not h₂).1,hm.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
