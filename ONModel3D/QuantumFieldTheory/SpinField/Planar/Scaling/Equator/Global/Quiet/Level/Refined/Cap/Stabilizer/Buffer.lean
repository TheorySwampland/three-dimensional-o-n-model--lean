module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Scene
import Mathlib.Tactic.Linarith

/-! Only a neighborhood of the observed disk needs to lie inside the comparison domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Refined.Cell (tile anchor anchor_mem index Resolves algebra envelope sheets wide)
open Refined.Congruence (Budget Catalog Named Lines Footprint Drawn ExactWindow constant)
open Refined.Refinement (live mem_live restrict)
open Refined.Boundary (keep)
open Refined.Reading (Mesh Inside)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {L : Set (ℂ × ℝ)} {s a u R r : ℝ} {E A : Set ℂ} {n : ℕ}
    {p q : Valuation.Grid (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {f : Finset (Finset ι) → ℝ}

def Buffer (A E : Set ℂ) (s : ℝ) : Prop :=
  ∀ z ∈ E, ∀ w, dist w z ≤ 36*s → w ∈ A

theorem Buffer.sub (h : Buffer A E s) (hs : 0 < s) : E ⊆ A :=
  fun z hz => h z hz z (by rw [dist_self]; linarith only [hs])

local notation "W" => envelope u
local notation "J" => index W D
local notation "B" => tile W D

theorem local_price (g : Congruence.Budget M x Ω n s R r) (k : Catalog s R L) (ha : s ≤ a)
    (hu : u ∈ Ioo (1:ℝ) 2) (w : Cell.Chart M W D)
    (t : Restricted (algebra M W D) x Ω (wide u a D) (J A) f)
    (hf : Cell.Fine B (a/8/4)) (hs : a ≤ 2*s)
    (he : Resolves W D E) (hA : Buffer A E s)
    (hv : Drawn L n W) (hd : Drawn L n E)
    (h₁ : Footprint p (anchor B) (live W D) s)
    (hg : ∀ i j, q.separated i j → wide u a D i j)
    (hl : Lines W D L n p) (hk : Lines W D L n q) :
    Boundary.Local p q (J E) (J A) f r := by
  intro e hc U hU
  have hi : keep p e U ∩ live W D ⊆ J A := by
    obtain ⟨i,hi⟩ := hc.1
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    have hx := Cell.anchor_inside he (Boundary.keep_subset _ _ _ hi)
    intro j hj'
    obtain ⟨hj',hy⟩ := Finset.mem_inter.mp hj'
    have hz := h₁.close j hy i (alive hj) (Boundary.close hj' hi)
    exact Cell.mem_index.mpr ⟨_,anchor_mem (mem_live.mp hy),hA _ hx _ hz⟩
  rw [show keep p e U ∩ J A = keep p e U ∩ live W D from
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

theorem far (m : Mesh M x Ω u a D f) (ha : Resolves W D A)
    (he : Resolves W D E) (hA : Buffer A E s) (hE : E ⊆ ball 0 2)
    (hs : a ≤ 2*s) (hl : 100*s ≤ 1) :
    Parity.Far (wide u a D) (sheets u a D) (J A)ᶜ (J E) := by
  refine Cell.far_of_anchors m.ratio m.step m.fine ?_
  intro i hi j hj
  have hv := Cell.anchor_inside he hj
  by_cases ht : (B i).Nonempty
  · by_contra! hm
    exact ha.miss (Finset.mem_compl.mp hi) (anchor_mem ht)
      (subset_closure (hA _ hv _ (by linarith only [hm,hs,m.step])))
  have hu : 5/2 ≤ dist (anchor B i) 0 := by rw [Cell.anchor_empty ht]; norm_num
  linarith only [hs,hl,hu,mem_ball.mp (hE hv),dist_triangle (anchor B i) (anchor B j) 0]

theorem value [TopologicalSpace.SeparableSpace H] (h : ExactWindow M u A E)
    (m : Mesh M x Ω u a D f) (ha : Resolves W D A) (he : Resolves W D E)
    (hA : Buffer A E s) (hE : E ⊆ ball 0 2) (hs : a ≤ 2*s) (hl : 100*s ≤ 1)
    (hw : Inside M A x Ω E) :
    Reading.value M x Ω u a D f E = constant M x Ω A E +
      Cap.Window.read u a E D (restrict (J A) f) := by
  have hi := hA.sub (by linarith only [m.step,hs])
  have hp : ∀ i j, (sheets u a D).separated i j → wide u a D i j :=
    fun _ _ => Cell.grid_far m.step (by linarith only [m.step]) m.fine
  have hr := (h.frame m.chart ha he hi).reduce m.tested hp (far m ha he hA hE hs hl)
    (by rw [ha.algebra_eq m.chart,he.algebra_eq m.chart]; exact hw.1)
    (by rw [ha.algebra_eq m.chart,he.algebra_eq m.chart]; exact hw.2)
  have h₀ : algebra M W D ∅ = M ∅ := by simp [algebra,Cell.pack]
  rw [← Cell.index_sdiff he,(ha.sdiff he).algebra_eq m.chart,ha.algebra_eq m.chart,
    he.algebra_eq m.chart,h₀] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
