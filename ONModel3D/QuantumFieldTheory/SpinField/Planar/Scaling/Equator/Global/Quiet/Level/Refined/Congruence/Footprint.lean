module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting the boundary windows does not require the same
coordinate functions on both grids. For each point of the net
use one actual nearby cell to supply the three labels. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set
open Refined.Valuation (Grid Strips edge edge_sub)
open Refined.Boundary (nearby Covers Fits Net Local multiplier multiplier_pos)
open Refined.Refinement (Ignores Length)

variable {ι : Type*} [DecidableEq ι] {p q : Grid ι} {s C r : ℝ}
    {z : ι → ℂ} {E : Set ℂ} {S X Y : Finset ι} {f : Finset ι → ℝ}

structure Footprint (p : Grid ι) (z : ι → ℂ) (X : Finset ι) (s : ℝ) : Prop where
  pos : 0 < s
  close : ∀ i ∈ X, ∀ j ∈ X, ¬p.separated i j → dist (z i) (z j) ≤ 36*s
  labels : ∀ i ∈ X, ∀ j ∈ X, dist (z i) (z j) ≤ 74*s →
    nearby p (p.x.label i,p.y.label i,p.z.label i) 100 j

namespace Footprint

omit [DecidableEq ι] in
theorem mono (h : Footprint p z X s) (hy : Y ⊆ X) : Footprint p z Y s :=
  ⟨h.pos,fun i hi j hj => h.close i (hy hi) j (hy hj),
    fun i hi j hj => h.labels i (hy hi) j (hy hj)⟩

omit [DecidableEq ι] in
theorem fits (h : Footprint p z X s) (g : Footprint q z X s) : Fits p q X 100 :=
  fun i hi j hj he => g.labels i hi j hj (by linarith only [h.close i hi j hj he,h.pos])

variable [Fintype ι]

theorem cover (h : Footprint p z X s) (he : IsOpen E) (hm : ∀ i ∈ X, i ∈ S ↔ z i ∈ E)
    {K : Finset ℂ} (hk : Net (frontier E) s K) :
    ∃ L, Covers p S X L 100 ∧ L.card ≤ K.card := by
  classical
  let φ (v : ℂ) := ∃ i ∈ X, dist (z i) v ≤ 37*s
  let d (i : ι) := (p.x.label i,p.y.label i,p.z.label i)
  let k (v : ℂ) := if hv : φ v then d hv.choose else (0,0,0)
  refine ⟨K.image k,?_,Finset.card_image_le⟩
  intro i hi hx j hj hy hn
  obtain ⟨u,hu,hd⟩ := Boundary.between he ((hm i hx).mp hi)
    (mt (hm j hy).mpr (Finset.mem_compl.mp hj))
  obtain ⟨v,hv,hv'⟩ := hk u hu
  have hw : dist (z i) v ≤ 37*s := by
    linarith only [h.close i hx j hy hn,dist_triangle (z i) u v,hd,hv']
  have hp : φ v := ⟨i,hx,hw⟩
  refine ⟨k v,Finset.mem_image_of_mem _ hv,?_⟩
  unfold k
  rw [dite_eq_left hp]
  exact h.labels _ hp.choose_spec.1 _ hx (by linarith only [hp.choose_spec.2,hw,dist_triangle_right (z hp.choose) (z i) v])

theorem compare (h : Footprint p z X s) (g : Footprint q z X s) (hs : s ≤ 1)
    (he : IsOpen E) (hm : ∀ i ∈ X, i ∈ S ↔ z i ∈ E) (hl : Length E C)
    (hf : Ignores X f) (hr : 0 ≤ r) (hp : Local p q S X f r) (hq : Local q p S X f r) :
    |edge (p.energy f) S / 2 - edge (q.energy f) S / 2| * s ≤ C * multiplier 100 100 * r := by
  obtain ⟨K,hk,hc⟩ := hl s h.pos hs
  obtain ⟨L,hl',hlk⟩ := h.cover he hm hk
  obtain ⟨M,hm',hmk⟩ := g.cover he hm hk
  have hh := Boundary.compare hl' hm' (h.fits g) (g.fits h) hf hr hp hq
  have hu : (L.card:ℝ) + M.card ≤ 2*K.card := by
    rw [two_mul]
    exact add_le_add (Nat.cast_le.mpr hlk) (Nat.cast_le.mpr hmk)
  have hv := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (multiplier_pos 100 100).le) hr)
  have hd : 2*(edge (p.energy f) S / 2 - edge (q.energy f) S / 2) =
      edge (q.project (p.energy f)) S - edge (p.project (q.energy f)) S := by
    conv_rhs => rw [← Pi.sub_apply,← edge_sub,← p.compare q,edge_sub,Pi.sub_apply]
    ring
  rw [← hd,abs_mul,abs_of_pos two_pos] at hv
  linarith only [mul_le_mul_of_nonneg_right hv h.pos.le,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (multiplier_pos 100 100).le) hr]

end Footprint
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
