module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Price
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The four inset pieces lie in the large frame, their collars are
disjoint, and the true lattice gap has the physical width (w/3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle

open Filter Finset
open Scaling.Equator.Plane (place)

variable {r : ℕ → ℝ} {u v : ℂ} {δ M w : ℝ} {i : ℕ}

private theorem separated_endpoints (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 < δ)
    {s : ℝ} (hs : 0 < s) {j k : Side} (hjk : j ≠ k) :
    ∃ d : Fin 2, coord (upper u v δ M j) d - s < coord (lower u v δ M k) d + s ∨
      coord (upper u v δ M k) d - s < coord (lower u v δ M j) d + s := by
  have hre : u.re ≤ v.re := hord 0
  have him : u.im ≤ v.im := hord 1
  cases j <;> cases k <;> try contradiction
  all_goals
    first
    | refine ⟨1, Or.inl ?_⟩
      dsimp [upper, lower, coord]
      linarith only [him, hδ, hs]
    | refine ⟨1, Or.inr ?_⟩
      dsimp [upper, lower, coord]
      linarith only [him, hδ, hs]
    | refine ⟨0, Or.inl ?_⟩
      dsimp [upper, lower, coord]
      linarith only [hre, hδ, hs]
    | refine ⟨0, Or.inr ?_⟩
      dsimp [upper, lower, coord]
      linarith only [hre, hδ, hs]

/-- Distinct buffered pieces are separated by a coordinate line. -/
theorem buffer_pair_line (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 < δ) (hw : 0 < w)
    {j k : Side} (hjk : j ≠ k) :
    LineSeparated (bufferArea u v δ M w j) (bufferArea u v δ M w k) := by
  have hs : 0 < 2 * w / 3 := by linarith only [hw]
  apply line_of_endpoints
  simpa only [coord_shift, sub_eq_add_neg] using separated_endpoints (M := M) hord hδ hs hjk

/-- The four buffered pieces are pairwise disjoint, and each collar
is outside its own hole. -/
theorem separated (hr : 0 < r i) (hord : ∀ d, coord u d ≤ coord v d)
    (hδ : 0 < δ) (hw : 0 < w) :
    Layer.separated (hole r u v δ M w) (collar r u v δ M w) i := by
  refine ⟨fun j => disjoint_left.mpr fun x hx hxc => (mem_sdiff.mp hxc).2 hx,
    fun j k hjk => ?_⟩
  simp only [hole_union_collar hr hw.le]
  refine disjoint_left.mpr fun x hx hk => ?_
  have hw' : 0 < 2 * w / 3 := by linarith only [hw]
  obtain ⟨d, hd | hd⟩ := separated_endpoints (M := M) hord hδ hw' hjk
  · have hx' := (mem_buffer hr).mp hx d
    have hk' := (mem_buffer hr).mp hk d
    linarith only [hx'.2, hk'.1, hd]
  · have hx' := (mem_buffer hr).mp hx d
    have hk' := (mem_buffer hr).mp hk d
    linarith only [hk'.2, hx'.1, hd]

/-- Every hole is within physical radius (M), with a gap of at
least (w/3) from the complement of its buffered piece. -/
theorem room (hr : 0 < r i) (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hframe : ∀ d, -M ≤ coord u d - δ ∧ coord v d + δ ≤ M) :
    Layer.room (hole r u v δ M w) (collar r u v δ M w) r M (w / 3) i := by
  have hre : u.re ≤ v.re := hord 0
  have him : u.im ≤ v.im := hord 1
  have hu₀ : -M ≤ u.re - δ := (hframe 0).1
  have hv₀ : v.re + δ ≤ M := (hframe 0).2
  have hu₁ : -M ≤ u.im - δ := (hframe 1).1
  have hv₁ : v.im + δ ≤ M := (hframe 1).2
  have hM : 0 ≤ M := by linarith only [hre, hu₀, hv₀, hδ]
  have hbound (j : Side) (d : Fin 2) :
      -M ≤ coord (lower u v δ M j) d ∧ coord (upper u v δ M j) d ≤ M := by
    cases j <;> fin_cases d <;> constructor <;> norm_num [lower, upper, coord] <;>
      linarith only [hre, him, hu₀, hv₀, hu₁, hv₁, hδ]
  intro j
  constructor
  · intro y hy
    refine norm_le_of_coord hr hM fun d => abs_le.mpr ?_
    obtain ⟨hl, hu⟩ := (mem_hole hr).mp hy d
    obtain ⟨ha, hb⟩ := hbound j d
    constructor <;> linarith only [hl, hu, ha, hb, hw]
  · intro y hy x hx
    rw [hole_union_collar hr hw] at hx
    have h := dist_inset hr (d := w) (e := 2 * w / 3) hy hx
    rw [show w - 2 * w / 3 = w / 3 by ring] at h
    exact h

theorem eventually_separated {l : Filter ℕ} (hr : Tendsto r l atTop)
    (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 < δ) (hw : 0 < w) :
    ∀ᶠ i in l, Layer.separated (hole r u v δ M w) (collar r u v δ M w) i :=
  (hr.eventually_gt_atTop 0).mono fun _ hi => separated hi hord hδ hw

theorem eventually_room {l : Filter ℕ} (hr : Tendsto r l atTop)
    (hord : ∀ d, coord u d ≤ coord v d) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hframe : ∀ d, -M ≤ coord u d - δ ∧ coord v d + δ ≤ M) :
    ∀ᶠ i in l, Layer.room (hole r u v δ M w) (collar r u v δ M w) r M (w / 3) i :=
  (hr.eventually_gt_atTop 0).mono fun _ hi => room hi hord hδ hw hframe

theorem buffer_lattice_line (hr : 0 < r i) (hδ : 0 < δ) (hw : 0 ≤ w) (j : Side) :
    LineSeparated (Local.rectangle u v)
      (point (r i) '' ↑(hole r u v δ M w j i ∪ collar r u v δ M w j i)) := by
  rw [hole_union_collar hr hw]
  have hs : point (r i) '' ↑(buffer r u v δ M w j i) ⊆ bufferArea u v δ M w j := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_bufferArea hr).mp hx
  obtain ⟨d, z, h | h⟩ := buffer_line (u := u) (v := v) (M := M) hδ hw j
  · exact ⟨d, z, Or.inl ⟨h.1, fun _ hx => h.2 _ (hs hx)⟩⟩
  · exact ⟨d, z, Or.inr ⟨fun _ hx => h.1 _ (hs hx), h.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle
end
