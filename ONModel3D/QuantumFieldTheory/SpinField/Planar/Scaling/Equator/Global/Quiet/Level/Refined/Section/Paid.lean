module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Partition
import Mathlib.Tactic.Linarith

/-! All charges arising in a strip expansion are covered by the
local bound. The diameter condition is inherited from the first
grid, and the gap condition from the second grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

variable {p q : Grid (Finset ι)} {h : Strips (Finset ι)} {k : ℕ}

open Refined.Parity (Tested Represents)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open Corner.Mix (reading)

variable {f : Finset (Finset ι) → ℝ}

open Refined.Boundary (paid Paid Local Position crosses keep_subset band_subset)
open Refined.Refinement (gap_x gap_y gap_z)

theorem Bound.paid (g : Bound M x Ω V E a b r) (w : Cell.Chart M V D)
    (t : Tested (algebra M V D) x Ω (Cell.apart (tile V D) (distance a b)) f)
    (hS : Named V D E a b n S) (hn : n ≤ 10) (hs : Narrow V D a b S)
    (hc : h.gap (Cell.apart (tile V D) (distance a b))) (hl : Layers V D E a b h) :
    paid h S f r := by
  intro k
  refine g.four w t ((hS.level hl k).more (by omega)) ((hS.below hl k).more (by omega))
    ((hS.level hl (k+1)).more (by omega)) (h.cut k hc (fun _ _ => trivial) trivial) (hs.mono ?_)
  rw [h.split]
  exact Finset.filter_subset ..

theorem Bound.local_window (g : Bound M x Ω V E a b r) (w : Cell.Chart M V D)
    (t : Tested (algebra M V D) x Ω (Cell.apart (tile V D) (distance a b)) f)
    (hS : Named V D E a b 6 S) (hs : Narrow V D a b S)
    (hg : ∀ i j, q.separated i j → Cell.apart (tile V D) (distance a b) i j)
    (hl : Lines V D E a b q) : Paid q S f r := by
  exact ⟨g.paid w t hS (by decide) hs (gap_x q hg) hl.x,
    fun e => g.paid w t (hS.banded hl.x e) (by decide)
      (hs.mono (band_subset ..)) (gap_y q hg) hl.y,
    fun e e' => g.paid w t ((hS.banded hl.x e).banded hl.y e') (by decide)
      (hs.mono ((band_subset ..).trans (band_subset ..))) (gap_z q hg) hl.z⟩

theorem narrow (hp : Position p (anchor (tile V D)) (live V D) s) (hb : s ≤ max a b)
    (hf : Cell.Fine (tile V D) (s/8)) (e : Window) (S : Finset (Finset ι)) :
    Narrow V D a b (keep p e S ∩ live V D) := by
  intro i hi j hj z hz v hv
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_inter.mp hj
  have hd := hp.size _ hi₂ _ hj₂ (Boundary.close hi₁ hj₁)
  let A := tile V D
  have hl := hf i z hz (anchor A i) (Cell.anchor_mem (mem_live.mp hi₂))
  have hr := hf j v hv (anchor A j) (Cell.anchor_mem (mem_live.mp hj₂))
  unfold size
  linarith only [hd,hb,hl,hr,hp.pos,dist_triangle z (anchor A i) v,
    dist_triangle_right (anchor A i) v (anchor A j)]

theorem Bound.localized (g : Bound M x Ω V E a b r) (w : Cell.Chart M V D)
    (t : Tested (algebra M V D) x Ω (Cell.apart (tile V D) (distance a b)) f)
    (hE : Resolves V D E)
    (hp : Position p (anchor (tile V D)) (live V D) s) (hb : s ≤ max a b)
    (hf : Cell.Fine (tile V D) (s/8))
    (hg : ∀ i j, q.separated i j → Cell.apart (tile V D) (distance a b) i j)
    (hl : Lines V D E a b p) (hk : Lines V D E a b q) :
    Local p q (index V D E) (live V D) f r := by
  intro e _ S hS
  exact g.local_window w t (((Named.test w.open_base hE hS).window hl e).trim)
    (narrow hp hb hf e S) hg hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
