module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Parity.Spaced
import Mathlib.Tactic.Linarith

/-! Geometric separation of actual measurements implies both kinds
of separation in the finite construction. The outer measurement is
allowed to include unused indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

open Physical (core hull thickness)
open Refined.Parity (Far)

variable {κ a : ℝ}

def sheets (κ a : ℝ) (D : ι → Set ℂ) := grid (tile (envelope κ) D) a
def wide (κ a : ℝ) (D : ι → Set ℂ) := apart (tile (envelope κ) D) (3*(a/8))

omit [Fintype ι] in
theorem anchor_bound (hκ : κ ∈ Ioo (1:ℝ) 2) (D : ι → Set ℂ) (T : Finset ι) :
    ‖anchor (tile (envelope κ) D) T‖ ≤ 6 := by
  by_cases ht : (tile (envelope κ) D T).Nonempty
  · have hu := mem_ball_zero_iff.mp (anchor_mem ht).1
    exact hu.le.trans (show chartRadius κ ≤ 6 by unfold chartRadius; linarith only [hκ.2])
  rw [anchor_empty ht]
  norm_num

theorem anchor_inside (d : Resolves A D E) (ht : T ∈ index A D E) :
    anchor (tile A D) T ∈ E :=
  d.piece ht (anchor_mem ((mem_index.mp ht).mono inter_subset_left))

theorem anchor_hull (hκ : κ ∈ Ioo (1:ℝ) 2) (e : Resolves (envelope κ) D (hull κ))
    (ht : T ∈ (index (envelope κ) D (hull κ))ᶜ) :
    anchor (tile (envelope κ) D) T ∉ hull κ := by
  by_cases h : (tile (envelope κ) D T).Nonempty
  · exact fun he => e.miss (Finset.mem_compl.mp ht) (anchor_mem h) (subset_closure he)
  rw [anchor_empty h,hull,mem_ball_zero_iff]
  norm_num
  linarith only [hull_small hκ]

theorem far_of_anchors (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (hf : Fine (tile (envelope κ) D) (a/8)) {U W : Finset (Finset ι)}
    (he : ∀ i ∈ U, ∀ j ∈ W, 16*a < dist (anchor (tile (envelope κ) D) i)
      (anchor (tile (envelope κ) D) j)) : Far (wide κ a D) (sheets κ a D) U W := by
  intro i hi j hj
  have h := grid_separates ha (anchor_bound hκ D i) (anchor_bound hκ D j) (he i hi j hj)
  exact ⟨grid_far ha (by linarith only [ha]) hf h,h⟩

theorem far (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    (hf : Fine (tile (envelope κ) D) (a/8)) (d : Resolves (envelope κ) D E)
    (e : Resolves (envelope κ) D F) (hg : ∀ z ∈ E, ∀ w ∈ F, 16*a < dist z w) :
    Far (wide κ a D) (sheets κ a D) (index (envelope κ) D E) (index (envelope κ) D F) :=
  far_of_anchors hκ ha hf fun _ hi _ hj => hg _ (anchor_inside d hi) _ (anchor_inside e hj)

theorem far_ring (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a) (hs : 24*a ≤ 1)
    (hf : Fine (tile (envelope κ) D) (a/8)) (d : Resolves (envelope κ) D (core κ))
    (e : Resolves (envelope κ) D (hull κ)) :
    Far (wide κ a D) (sheets κ a D) (index (envelope κ) D (core κ))
      (index (envelope κ) D (hull κ))ᶜ := by
  have ht : 1/3 < thickness κ := one_div_lt_one_div_of_lt
    (by linarith only [hκ.1]) (by linarith only [hκ.2])
  refine far_of_anchors hκ ha hf ?_
  intro i hi j hj
  have hl := mem_ball.mp (anchor_inside d hi)
  have hu := le_of_not_gt (mt mem_ball.mpr (anchor_hull hκ e hj))
  linarith only [ht,hs,hl,hu,dist_triangle
    (anchor (tile (envelope κ) D) j) (anchor (tile (envelope κ) D) i) 0,dist_comm
    (anchor (tile (envelope κ) D) i) (anchor (tile (envelope κ) D) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
