module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Rate
import Mathlib.Tactic.Linarith

/-! Every nonempty crossing window lies inside the chosen belt.
Trimming to the belt does not change any of these windows or
introduce new cuts on their boundary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric
open Refined.Cell (tile index Resolves algebra anchor anchor_mem)
open Refined.Valuation (Grid)
open Refined.Boundary (Position keep crosses)
open Refined.Refinement (live mem_live)
open Refined.Section (Named Lines distance)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {V E T : Set ℂ} {D : ι → Set ℂ}
    {S : Finset (Finset ι)} {a b r s : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {p q : Grid (Finset ι)} {f : Finset (Finset ι) → ℝ}

def Margin (E T : Set ℂ) (s : ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∉ E, ∀ z, dist z x ≤ 18*s → dist z y ≤ 18*s → z ∈ T

theorem Margin.annulus {i o : ℝ} (c : ℂ) (hl : 18*s < b-i) (hr : 18*s < o-b) :
    Margin (ball c b) (ball c o \ closure (ball c i)) s := by
  intro x hx y hy z h₁ h₂
  have hd : b ≤ dist y c := le_of_not_gt fun h => hy (mem_ball.mpr h)
  exact ⟨mem_ball.mpr (by linarith only [mem_ball.mp hx,h₁,hr,dist_triangle z x c]),
    fun hz => by linarith only [hd,h₂,hl,dist_triangle y z c,dist_comm z y,
      mem_closedBall.mp (closure_ball_subset_closedBall hz)]⟩

theorem alive : index V D T ⊆ live V D :=
  fun _ hi => mem_live.mpr ((Cell.mem_index.mp hi).mono inter_subset_left)

theorem restricted_position (hp : Position p (anchor (tile V D)) (live V D) s) (T : Set ℂ) :
    Position p (anchor (tile V D)) (index V D T) s :=
  ⟨hp.pos,fun i hi => hp.x i (alive hi),fun i hi => hp.y i (alive hi),
    fun i hi => hp.zed i (alive hi),fun i hi j hj => hp.size i (alive hi) j (alive hj)⟩

theorem touches (hd : Margin E T s) (he : Resolves V D E)
    (hp : Position p (anchor (tile V D)) (live V D) s) {e : Boundary.Window}
    (h : crosses p (index V D E) (index V D T) e) (S : Finset (Finset ι)) :
    keep p e S ∩ live V D ⊆ index V D T := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_inter.mp hj
  have hu := alive hi'
  have hv := alive hj'
  have hx := (he.mem (anchor_mem (mem_live.mp hu))).mp (Boundary.keep_subset _ _ _ hi)
  have hy := mt (he.mem (anchor_mem (mem_live.mp hv))).mpr
    (Finset.mem_compl.mp (Boundary.keep_subset _ _ _ hj))
  intro k hk
  obtain ⟨hk,hk'⟩ := Finset.mem_inter.mp hk
  exact Cell.mem_index.mpr ⟨_,anchor_mem (mem_live.mp hk'),hd _ hx _ hy _
    (hp.size _ hk' _ hu (Boundary.close hk hi)) (hp.size _ hk' _ hv (Boundary.close hk hj))⟩

theorem Rate.localized (g : Rate M x Ω V E T a b r) (w : Cell.Chart M V D) (ht : Resolves V D T)
    (t : Restricted (algebra M V D) x Ω (Cell.apart (tile V D) (distance a b)) (index V D T) f)
    (he : Resolves V D E) (hd : Margin E T s)
    (hp : Position p (anchor (tile V D)) (live V D) s) (hb : s ≤ max a b)
    (hf : Cell.Fine (tile V D) (s/8))
    (hg : ∀ i j, q.separated i j → Cell.apart (tile V D) (distance a b) i j)
    (hl : Lines V D E a b p) (hk : Lines V D E a b q) :
    Boundary.Local p q (index V D E) (index V D T) f r := by
  intro e hc S hS
  have hi := touches hd he hp hc S
  rw [show keep p e S ∩ index V D T = keep p e S ∩ live V D from
    Finset.Subset.antisymm (Finset.inter_subset_inter Finset.Subset.rfl alive)
      (Finset.subset_inter Finset.inter_subset_left hi)]
  exact g.window w ht t (((Named.test w.open_base he hS).window hl e).trim) hi
    (Section.narrow hp hb hf e S) hg hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
