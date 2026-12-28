module

public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

/-! Successive insertion of centers with a fixed fraction of the
current nearest-neighbor distance protected. Every radius is capped
at one, including the initial distance to the empty configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open scoped Classical

variable {E : Type*} [MetricSpace E] {S : Finset E} {x y z : E} {c : ℝ}

def gap (S : Finset E) (y : E) :=
  (insert (1:ℝ) (S.image (dist y))).min' ⟨1,Finset.mem_insert_self ..⟩

def radius (S : Finset E) (x : E) := gap (S.erase x) x

def Admits (c : ℝ) (S : Finset E) (y : E) : Prop :=
  ∀ x ∈ S, c * radius S x ≤ dist y x

theorem gap_le_one (S : Finset E) (y : E) : gap S y ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self ..)

theorem gap_le (y : E) (hx : x ∈ S) : gap S y ≤ dist y x :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

theorem gap_cases (S : Finset E) (y : E) :
    gap S y = 1 ∨ ∃ x ∈ S, dist y x = gap S y :=
  (Finset.mem_insert.mp (Finset.min'_mem _ _)).imp_right Finset.mem_image.mp

theorem gap_pos (hy : y ∉ S) : 0 < gap S y := by
  rcases gap_cases S y with h | ⟨x,hx,he⟩
  · rw [h]
    exact zero_lt_one
  rw [← he]
  exact dist_pos.mpr (fun h => hy (h.symm ▸ hx))

theorem radius_pos (S : Finset E) (x : E) : 0 < radius S x :=
  gap_pos (Finset.notMem_erase _ _)

theorem radius_le (hz : z ∈ S) (he : z ≠ x) : radius S x ≤ dist x z :=
  gap_le _ (Finset.mem_erase.mpr ⟨he,hz⟩)

theorem Admits.new (h : Admits c S y) (hc : 0 < c) : y ∉ S := by
  intro hy
  exact (mul_pos hc (radius_pos S y)).not_ge ((h y hy).trans_eq (dist_self y))

theorem radius_new (hy : y ∉ S) : radius (insert y S) y = gap S y := by
  rw [radius,Finset.erase_insert hy]

theorem gap_insert (S : Finset E) (x y : E) :
    gap (insert y S) x = min (gap S x) (dist x y) := by
  apply le_antisymm
  · refine le_min ?_ (gap_le _ (Finset.mem_insert_self ..))
    rcases gap_cases S x with h | ⟨z,hz,he⟩
    · rw [h]
      exact gap_le_one ..
    rw [← he]
    exact gap_le _ (Finset.mem_insert_of_mem hz)
  rcases gap_cases (insert y S) x with h | ⟨z,hz,he⟩
  · rw [h]
    exact (min_le_left _ _).trans (gap_le_one ..)
  rw [← he]
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact min_le_right ..
  exact (min_le_left _ _).trans (gap_le _ h)

theorem radius_insert (hne : x ≠ y) :
    radius (insert y S) x = min (radius S x) (dist y x) := by
  rw [radius,Finset.erase_insert_of_ne hne.symm,gap_insert,dist_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
