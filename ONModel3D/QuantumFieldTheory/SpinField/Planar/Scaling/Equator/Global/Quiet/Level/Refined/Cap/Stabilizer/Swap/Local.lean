module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Lines
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Price
import Mathlib.Tactic.Linarith

/-! On narrow crossing windows the support count and the physical cost are unchanged when the gap condition is imposed just on active cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric
open Cap.Window (ring)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Valuation (Grid Strips)
open Refined.Refinement (live mem_live gap_x gap_y gap_z)
open Refined.Boundary (paid Paid band_subset keep)
open Refined.Congruence (Named Drawn Catalog Lines Layers Footprint)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {L : Set (ℂ × ℝ)} {s a u R r : ℝ} {c : ℂ} {b i o : ℝ} {n l : ℕ}
    {S : Finset (Finset ι)} {h : Strips (Finset ι)} {p q : Grid (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {v Ω : H} {f : Finset (Finset ι) → ℝ}

local notation "W" => envelope u
local notation "J" => index W D
local notation "B" => tile W D
local notation "T" => ring c i o
local notation "E" => ball c b

variable (g : Congruence.Budget M v Ω n s R r) (k : Catalog s R L) (ha : s ≤ a)
    (hu : u ∈ Ioo (1:ℝ) 2) (w : Cell.Chart M (envelope u) D)
    (t : Restricted (algebra M (envelope u) D) v Ω (wide u a D) (index (envelope u) D (ring c i o)) f)
include g k ha hu w t

theorem strip (hS : Named W D L l S) (hi : S ⊆ J T) (hn : l ≤ 12*n)
    (hs : Section.Narrow W D (2*s) (2*s) S)
    (hc : h.gap (limited (wide u a D) (J T))) (hl : Layers W D L n h) : paid h S f r := by
  intro j
  refine g.four k ha hu w t ((hS.level hl j).more (by omega))
    ((hS.below hl j).more (by omega)) ((hS.level hl (j+1)).more (by omega))
    (release (h.cut j hc (ok := (· ⊆ J T)) (fun h₁ h₂ => h₂.trans h₁) hi)) (hs.mono ?_)
  rw [h.split]
  exact Finset.filter_subset ..

theorem cost (hS : Named W D L (2*n+6*n) S) (hi : S ⊆ J T)
    (hs : Section.Narrow W D (2*s) (2*s) S)
    (hg : ∀ i j, q.separated i j → limited (wide u a D) (J T) i j)
    (hl : Lines W D L n q) : Paid q S f r :=
  ⟨strip g k ha hu w t hS hi (by omega) hs (gap_x q hg) hl.x,
    fun e => strip g k ha hu w t (hS.banded hl.x e) ((band_subset ..).trans hi) (by omega)
      (hs.mono (band_subset ..)) (gap_y q hg) hl.y,
    fun e e' => strip g k ha hu w t ((hS.banded hl.x e).banded hl.y e')
      (((band_subset ..).trans (band_subset ..)).trans hi) (by omega)
      (hs.mono ((band_subset ..).trans (band_subset ..))) (gap_z q hg) hl.z⟩

theorem localized (hf : Cell.Fine B (a/8/4)) (hs : a ≤ 2*s)
    (he : Resolves W D E) (hA : Active p W D E T)
    (hv : Drawn L n W) (hd : Drawn L n E)
    (h₁ : Footprint p (anchor B) (J T) s)
    (hg : ∀ i j, q.separated i j → limited (wide u a D) (J T) i j)
    (hl : Lines W D L n p) (hk : Lines W D L n q) :
    Boundary.Local p q (J E) (J T) f r := by
  intro e hc U hU
  have hi := hA e hc U
  rw [show keep p e U ∩ J T = keep p e U ∩ live W D from
    Finset.Subset.antisymm (Finset.inter_subset_inter Finset.Subset.rfl alive)
      (Finset.subset_inter Finset.inter_subset_left hi)]
  refine cost g k ha hu w t (((Named.test w.open_base he hv hd hU).window hl e).trim)
    hi ?_ hg hk
  intro l h₀ j h₂ z hz v hh
  have h₃ := h₁.close _ (hi h₀) _ (hi h₂)
    (Boundary.close (Finset.mem_inter.mp h₀).1 (Finset.mem_inter.mp h₂).1)
  have h₄ := anchor_mem (mem_live.mp (Finset.mem_inter.mp h₀).2)
  have h₅ := anchor_mem (mem_live.mp (Finset.mem_inter.mp h₂).2)
  rw [Section.size,max_self]
  linarith only [h₁.pos,hs,h₃,hf l _ hz _ h₄,hf j _ h₅ _ hh,
    dist_triangle z (anchor B l) v,dist_triangle (anchor B l) (anchor B j) v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
