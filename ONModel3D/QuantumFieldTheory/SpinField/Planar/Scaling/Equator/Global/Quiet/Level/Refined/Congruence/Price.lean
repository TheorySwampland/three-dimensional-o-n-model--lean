module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Compare
import Mathlib.Tactic.Linarith

/-! Every increment that occurs on an active window is a
small physical charge. Only the original and transformed circle
lists are needed, even if the partition has extra test regions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Metric Set
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Valuation (Grid Strips)
open Refined.Section (charge Narrow)
open Refined.Refinement (live mem_live gap_x gap_y gap_z)
open Refined.Boundary (paid Paid band_subset keep)
open Refined.Cap (Restricted alive)
open Refined.Dyadic (Small Supports)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {L : Set (ℂ × ℝ)} {s a u R r : ℝ} {V E A B T : Set ℂ} {n m : ℕ}
    {S X Y : Finset (Finset ι)} {h : Strips (Finset ι)} {p q : Grid (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {f : Finset (Finset ι) → ℝ}

theorem Catalog.supports (g : Catalog s R L) (hv : Drawn L n V)
    (ha : Drawn L n A) (hb : Drawn L n B) : ∃ K, Supports K s R (3*n) V A B := by
  classical
  obtain ⟨I,h₁,h₁',h₁''⟩ := hv
  obtain ⟨J,h₂,h₂',h₂''⟩ := ha
  obtain ⟨K,h₃,h₃',h₃''⟩ := hb
  have hm : ∀ i ∈ I ∪ J ∪ K, i ∈ L := by
    intro i hi
    simp only [Finset.mem_union] at hi
    exact hi.elim (fun h => h.elim (h₁' _) (h₂' _)) (h₃' _)
  refine ⟨I ∪ J ∪ K,?_,fun i hi => g.room i (hm i hi),fun i hi => g.radius i (hm i hi),
    fun i hi j hj => g.gap i (hm i hi) j (hm j hj),?_⟩
  · have hh := Finset.card_union_le I J
    have hk := Finset.card_union_le (I ∪ J) K
    omega
  intro z hz
  rcases union_subset_union (union_subset_union h₁'' h₂'') h₃'' hz with (hz|hz)|hz
  · obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i,by simp [hi],hz⟩
  · obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i,by simp [hi],hz⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨i,by simp [hi],hz⟩

def Budget (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (n : ℕ) (s R r : ℝ) : Prop :=
  ∀ U A B, Dyadic.Small (3*(14*n)) s R U A B → |charge M x Ω U A B| ≤ r

namespace Budget

local notation "W" => envelope u
local notation "J" => index W D
local notation "B" => tile W D

variable (g : Budget M x Ω n s R r) (k : Catalog s R L) (ha : s ≤ a)
    (hu : u ∈ Ioo (1:ℝ) 2) (w : Cell.Chart M (envelope u) D)
    (t : Restricted (algebra M (envelope u) D) x Ω (wide u a D) (index (envelope u) D T) f)
include g k ha hu w t

theorem four (h₀ : Named W D L (14*n) S) (h₁ : Named W D L (14*n) X)
    (h₂ : Named W D L (14*n) Y) (hc : Valuation.Cut (wide u a D) (· ⊆ J T) S X Y)
    (hs : Narrow W D (2*s) (2*s) (S ∪ X ∪ Y)) :
    |Valuation.four f S X Y| ≤ r := by
  obtain ⟨U,hv,hv'⟩ := h₀
  obtain ⟨P,hp,hp'⟩ := h₁
  obtain ⟨Q,hq,hq'⟩ := h₂
  have hh := (hv.union hp).union hq
  rw [Section.value w (t.reads hc).1 hv hp hq]
  refine g U P Q ⟨hv.resolves.opened,hp.resolves.opened,hq.resolves.opened,
    hh.resolves.inside.trans (ball_subset_ball ?_),hv.disjoint hp w hc.left,hv.disjoint hq w hc.right,
    ?_,?_,k.supports hv' hp' hq'⟩
  · unfold Cell.chartRadius
    linarith only [hu.2]
  · intro z hz v h
    have he : 3*(a/8) ≤ dist z v := hp.far hq w hc.apart z hz v h
    linarith only [ha,he]
  intro z hz v h
  have he : Section.size (2*s) (2*s) ≥ dist z v := hh.near hh w hs z hz v h
  rw [Section.size,max_self] at he
  linarith only [he]

theorem strip (hS : Named W D L m S) (hi : S ⊆ J T) (hn : m ≤ 12*n)
    (hs : Narrow W D (2*s) (2*s) S)
    (hc : h.gap (wide u a D)) (hl : Layers W D L n h) : paid h S f r := by
  intro j
  refine g.four k ha hu w t ((hS.level hl j).more (by omega))
    ((hS.below hl j).more (by omega)) ((hS.level hl (j+1)).more (by omega))
    (h.cut j hc (ok := (· ⊆ J T)) (fun h₁ h₂ => h₂.trans h₁) hi) (hs.mono ?_)
  rw [h.split]
  exact Finset.filter_subset ..

theorem window (hS : Named W D L (2*n+6*n) S) (hi : S ⊆ J T)
    (hs : Narrow W D (2*s) (2*s) S) (hg : ∀ i j, q.separated i j → wide u a D i j)
    (hl : Lines W D L n q) : Paid q S f r :=
  ⟨g.strip k ha hu w t hS hi (by omega) hs (gap_x q hg) hl.x,
    fun e => g.strip k ha hu w t (hS.banded hl.x e) ((band_subset ..).trans hi) (by omega)
      (hs.mono (band_subset ..)) (gap_y q hg) hl.y,
    fun e e' => g.strip k ha hu w t ((hS.banded hl.x e).banded hl.y e')
      (((band_subset ..).trans (band_subset ..)).trans hi) (by omega)
      (hs.mono ((band_subset ..).trans (band_subset ..))) (gap_z q hg) hl.z⟩

theorem localized (hf : Cell.Fine B (a/8/4)) (hs : a ≤ 2*s) (hr : 100*s ≤ 1)
    (he : Resolves W D E) (hE : E ⊆ ball 0 2) (ht : ball 0 (5/2) ⊆ T)
    (hv : Drawn L n W) (hd : Drawn L n E)
    (h₁ : Footprint p (anchor B) (live W D) s)
    (hg : ∀ i j, q.separated i j → wide u a D i j)
    (hl : Lines W D L n p) (hk : Lines W D L n q) :
    Boundary.Local p q (J E) (J T) f r := by
  intro e hc U hU
  have hi : keep p e U ∩ live W D ⊆ J T := by
    obtain ⟨i,hi⟩ := hc.1
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    have hx := mem_ball.mp (hE (Cell.anchor_inside he (Boundary.keep_subset _ _ _ hi)))
    intro j hj'
    obtain ⟨hj',hy⟩ := Finset.mem_inter.mp hj'
    have hz := h₁.close j hy i (alive hj) (Boundary.close hj' hi)
    exact Cell.mem_index.mpr ⟨_,anchor_mem (mem_live.mp hy),ht (mem_ball.mpr
      (by linarith only [hx,hz,hr,dist_triangle (anchor B j) (anchor B i) 0]))⟩
  rw [show keep p e U ∩ J T = keep p e U ∩ live W D from
    Finset.Subset.antisymm (Finset.inter_subset_inter Finset.Subset.rfl alive)
      (Finset.subset_inter Finset.inter_subset_left hi)]
  refine g.window k ha hu w t (((Named.test w.open_base he hv hd hU).window hl e).trim) hi ?_ hg hk
  intro i hi j hj z hz v hh
  obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
  rw [Section.size,max_self]
  linarith only [h₁.pos,hs,h₁.close i hi' j hj' (Boundary.close hi hj),
    hf i _ hz _ (anchor_mem (mem_live.mp hi')),hf j _ (anchor_mem (mem_live.mp hj')) _ hh,
    dist_triangle z (anchor B i) v,dist_triangle (anchor B i) (anchor B j) v]

end Budget
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
