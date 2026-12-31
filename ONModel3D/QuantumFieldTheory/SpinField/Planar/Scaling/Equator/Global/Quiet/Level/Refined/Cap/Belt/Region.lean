module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Paid
import Mathlib.Tactic.Linarith

/-! The two positive margins separate each end from the required
opposite side in both the primitive and grid senses. Empty atoms
are assigned the same remote anchor as in the finite chart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Set Metric
open Refined.Cell (envelope tile Resolves index index_mono index_sdiff algebra sheets wide)
open Refined.Parity (Far)
open Refined.Reading (Mesh)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {x Ω : H}
    {κ a b i o : ℝ} {f : Finset (Finset ι) → ℝ}

namespace Pair


variable (h : Pair M κ c b a i o)
    (m : Mesh M x Ω κ a D f)
    (d : Resolves (envelope κ) D (ball c i)) (e : Resolves (envelope κ) D (ball c b))
    (u : Resolves (envelope κ) D (ball c o))

private theorem nested_of {B X Y Z : Set ℂ}
    (c : Cell.Chart M B D)
    (d : Resolves B D X) (e : Resolves B D Y) (u : Resolves B D Z)
    (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z)
    (hi : Cell.InteriorExact M B X) (hy : Cell.InteriorExact M B Y)
    (hs : Cell.ExteriorExact M B Y) (ho : Cell.ExteriorExact M B Z)
    (hr : Cell.InteriorExact M Y X) (ht : Cell.ExteriorExact M B (Z \ closure Y))
    (hv : Cell.ExteriorExact M B (Z \ closure X)) :
    Belt.Nested (algebra M B D) (index B D X) (index B D Y) (index B D Z) := by
  refine ⟨index_mono h₁,index_mono h₂,d.exact c hi,e.exact c hy,e.exact_compl c hs,
    u.exact_compl c ho,?_,?_,?_⟩
  · rw [d.algebra_eq c,e.algebra_eq c,← index_sdiff d,(e.sdiff d).algebra_eq c]
    exact hr
  · rw [← index_sdiff e]
    exact (u.sdiff e).exact_compl c ht
  rw [← index_sdiff d]
  exact (u.sdiff d).exact_compl c hv

include h m d e u in
theorem nested :
    Belt.Nested (algebra M (envelope κ) D) ((index (envelope κ) D) (ball c i)) ((index (envelope κ) D) (ball c b)) ((index (envelope κ) D) (ball c o)) :=
  nested_of m.chart d e u (ball_subset_ball h.cuts.lower.le) (ball_subset_ball h.cuts.upper.le)
    (by unfold envelope; exact h.cuts.core) h.target.inner h.target.outer
    (by unfold envelope; exact h.cuts.hull) h.cuts.ring
    (by unfold envelope; exact h.cuts.outer_ring) (by unfold envelope; exact h.cuts.belt)

include h in
private theorem outside {r : ℝ} (hr : r ≤ o)
    (w : Resolves (envelope κ) D (ball c r))
    {k : Finset ι} (hk : k ∈ ((index (envelope κ) D) (ball c r))ᶜ) : r ≤ dist ((Cell.anchor (tile (envelope κ) D)) k) c := by
  by_cases ht : (tile (envelope κ) D k).Nonempty
  · exact le_of_not_gt fun h' => w.miss (Finset.mem_compl.mp hk) (Cell.anchor_mem ht)
      (subset_closure (mem_ball.mpr h'))
  rw [Cell.anchor_empty ht]
  have hd : dist (6:ℂ) 0 = 6 := by norm_num
  have hn := h.cuts.room
  unfold Cell.chartRadius at hn
  linarith only [hn,h.target.ratio.2,dist_triangle (6:ℂ) c 0,hr,hd]

include h m d e u in
theorem far :
    Far (wide κ a D) (sheets κ a D) ((index (envelope κ) D) (ball c i)) ((index (envelope κ) D) (ball c b))ᶜ ∧
      Far (wide κ a D) (sheets κ a D) ((index (envelope κ) D) (ball c o))ᶜ ((index (envelope κ) D) (ball c b) \ (index (envelope κ) D) (ball c i)) := by
  constructor
  · refine Cell.far_of_anchors m.ratio m.step m.fine ?_
    intro k hk l hl
    have hi := mem_ball.mp (Cell.anchor_inside d hk)
    have ho := h.outside h.cuts.upper.le e hl
    linarith only [hi,ho,h.left.1,h.step,dist_triangle ((Cell.anchor (tile (envelope κ) D)) l) ((Cell.anchor (tile (envelope κ) D)) k) c,dist_comm ((Cell.anchor (tile (envelope κ) D)) k) ((Cell.anchor (tile (envelope κ) D)) l)]
  refine Cell.far_of_anchors m.ratio m.step m.fine ?_
  intro k hk l hl
  have hi := mem_ball.mp (Cell.anchor_inside e (Finset.mem_sdiff.mp hl).1)
  have ho := h.outside le_rfl u hk
  linarith only [hi,ho,h.right.1,h.step,dist_triangle ((Cell.anchor (tile (envelope κ) D)) k) ((Cell.anchor (tile (envelope κ) D)) l) c]

end Pair
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
