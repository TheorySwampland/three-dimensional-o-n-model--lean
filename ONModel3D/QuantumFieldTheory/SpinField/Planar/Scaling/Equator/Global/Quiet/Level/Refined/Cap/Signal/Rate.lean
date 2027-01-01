module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Linear

/-! The combined primitive obeys every local four-cut estimate
before the absolute value is taken. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric
open Refined.Cell (tile index Resolves algebra)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (paid Paid band_subset)
open Refined.Section (Cut Named Narrow Lines Layers distance charge)
open Refined.Refinement (gap_x gap_y gap_z)

variable {β : Type} [Fintype β] {c : β → ℝ} {ι : Type} [DecidableEq ι] [Fintype ι] {V E T : Set ℂ} {D : ι → Set ℂ}
    {S X Y : Finset (Finset ι)} {n : ℕ} {a b r : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : β → H} {Ω : H}
    {q : Grid (Finset ι)} {h : Strips (Finset ι)} {f : β → Finset (Finset ι) → ℝ}

def Rate (c : β → ℝ) (M : Set ℂ → VonNeumannAlgebra H) (x : β → H) (Ω : H) (V E T : Set ℂ) (a b r : ℝ) : Prop :=
  ∀ U A B, Cut V E a b U A B → U ∪ A ∪ B ⊆ closure T → |∑ i, c i * charge M (x i) Ω U A B| ≤ r

namespace Rate

variable (g : Rate c M x Ω V E T a b r) (w : Cell.Chart M V D) (ht : Resolves V D T)
    (t : ∀ i, Restricted (algebra M V D) (x i) Ω (Cell.apart (tile V D) (distance a b)) (index V D T) (f i))

include g w ht t

theorem four (hu : Named V D E a b 12 S) (ha : Named V D E a b 12 X)
    (hb : Named V D E a b 12 Y)
    (hc : Valuation.Cut (Cell.apart (tile V D) (distance a b)) (· ⊆ index V D T) S X Y)
    (hs : Narrow V D a b (S ∪ X ∪ Y)) :
    |Valuation.four (mix c f) S X Y| ≤ r := by
  obtain ⟨U,hu,hu'⟩ := hu
  obtain ⟨A,ha,ha'⟩ := ha
  obtain ⟨B,hb,hb'⟩ := hb
  have k := (hu.union ha).union hb
  rw [Signal.four]
  have he (i : β) := Section.value w ((t i).reads hc).1 hu ha hb
  simp only [he]
  exact g U A B ⟨hu.resolves.opened,ha.resolves.opened,hb.resolves.opened,k.resolves.inside,
    hu',ha',hb',hu.disjoint ha w hc.left,hu.disjoint hb w hc.right,ha.far hb w hc.apart,
    k.near k w hs⟩ (k.extend w isClosed_closure (fun _ hi => (ht.piece (hc.valid hi)).trans subset_closure))

theorem strip (hS : Named V D E a b n S) (hi : S ⊆ index V D T)
    (hn : n ≤ 10) (hs : Narrow V D a b S)
    (hc : h.gap (Cell.apart (tile V D) (distance a b))) (hl : Layers V D E a b h) :
    paid h S (mix c f) r := by
  intro k
  refine g.four w ht t ((hS.level hl k).more (by omega)) ((hS.below hl k).more (by omega))
    ((hS.level hl (k+1)).more (by omega))
    (h.cut k hc (ok := (· ⊆ index V D T)) (fun h₁ h₂ => h₂.trans h₁) hi) (hs.mono ?_)
  rw [h.split]
  exact Finset.filter_subset ..

theorem window (hS : Named V D E a b 6 S) (hi : S ⊆ index V D T)
    (hs : Narrow V D a b S) (hg : ∀ i j, q.separated i j → Cell.apart (tile V D) (distance a b) i j)
    (hl : Lines V D E a b q) : Paid q S (mix c f) r := by
  exact ⟨g.strip w ht t hS hi (by decide) hs (gap_x q hg) hl.x,
    fun e => g.strip w ht t (hS.banded hl.x e) ((band_subset ..).trans hi) (by decide)
      (hs.mono (band_subset ..)) (gap_y q hg) hl.y,
    fun e e' => g.strip w ht t ((hS.banded hl.x e).banded hl.y e')
      (((band_subset ..).trans (band_subset ..)).trans hi) (by decide)
      (hs.mono ((band_subset ..).trans (band_subset ..))) (gap_z q hg) hl.z⟩

open Refined.Boundary (Position keep)
open Refined.Refinement (live)
open Refined.Cell (anchor)

theorem localized {p : Grid (Finset ι)} {s : ℝ}
    (he : Resolves V D E) (hd : Margin E T s)
    (hp : Position p (anchor (tile V D)) (live V D) s) (hb : s ≤ max a b)
    (hf : Cell.Fine (tile V D) (s/8))
    (hg : ∀ i j, q.separated i j → Cell.apart (tile V D) (distance a b) i j)
    (hl : Lines V D E a b p) (hk : Lines V D E a b q) :
    Boundary.Local p q (index V D E) (index V D T) (mix c f) r := by
  intro e hc S hS
  have hi := touches hd he hp hc S
  rw [show keep p e S ∩ index V D T = keep p e S ∩ live V D from
    Finset.Subset.antisymm (Finset.inter_subset_inter Finset.Subset.rfl alive)
      (Finset.subset_inter Finset.inter_subset_left hi)]
  exact g.window w ht t (((Named.test w.open_base he hS).window hl e).trim) hi
    (Section.narrow hp hb hf e S) hg hk

end Rate
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
