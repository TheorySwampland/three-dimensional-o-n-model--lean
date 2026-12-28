module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cell

import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # The rotated net around a root in the half-open lattice cell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

namespace Net

/-- The Euclidean cutoff, made finite by its containing lattice box. -/
def cells (k : ℕ) (M : ℝ) : Finset Site :=
  (box ⌈100 * k * M⌉₊).filter fun i => radius (embed i) ≤ max 0 (100 * k * M)

abbrev Index (k : ℕ) (M : ℝ) := ↥(cells k M)

def origin (k : ℕ) (M : ℝ) : Index k M :=
  ⟨0, Finset.mem_filter.mpr ⟨mem_box_norm.mpr (by simp), by
    simp [radius, embed]⟩⟩

def relative (k : ℕ) (i : Site) : Point 2 := (k : ℝ)⁻¹ • embed i

def center (k : ℕ) (ℓ : ℝ) (x : Point 2) (g : SpinGroup 3) (i : Site) : Point 2 :=
  Root.offset x + ℓ • turn g (relative k i)

/-- Lattice steps in the support cube for one root and its local reports. -/
def reach (ℓ M : ℝ) : ℕ := ⌈102 * ℓ * M⌉₊

def capacity (k : ℕ) : ℝ := 1 + 2 * (203 * (k : ℝ)) ^ 3

variable {k : ℕ} {ℓ M : ℝ}

theorem capacity_pos (k : ℕ) : 0 < capacity k := by unfold capacity; positivity

theorem channels (hk : 1 ≤ (k : ℝ)) (hM : 1 ≤ M) :
    dimension (Index k M) ≤ capacity k * M ^ 3 := by
  have h : (Fintype.card (Index k M) : ℝ) ≤ (203 * (k : ℝ) * M) ^ 3 := by
    rw [Fintype.card_coe]
    have hb : (cells k M).card ≤ (box ⌈100 * k * M⌉₊).card :=
      Finset.card_filter_le _ _
    rw [box_card] at hb
    have he : ((cells k M).card : ℝ) ≤ (2 * (⌈100 * k * M⌉₊ : ℝ) + 1) ^ 3 := by
      exact_mod_cast hb
    refine he.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * (k : ℝ) * M)
    linarith [one_le_mul_of_one_le_of_one_le hk hM]
  simp only [dimension, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    capacity]
  nlinarith [one_le_pow₀ hM (n := 3)]

theorem radial (hk : 1 ≤ (k : ℝ)) (hM : 1 ≤ M) (i : Site) (g : SpinGroup 3) :
    i ∈ cells k M ↔ radius (turn g (relative k i)) ≤ 100 * M := by
  have hk' : 0 < (k : ℝ) := zero_lt_one.trans_le hk
  rw [turn_radius, relative, Geometry.radius_smul (inv_pos.mpr hk').le,
    inv_mul_le_iff₀ hk', cells, Finset.mem_filter, max_eq_right (by positivity),
    show (k : ℝ) * (100 * M) = 100 * k * M by ring]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  rw [mem_box_norm, ← norm_embed]
  exact (Scaling.Collision.norm_le_radius _).trans (hi.trans (Nat.le_ceil _))

theorem center_bound (hk : 1 ≤ (k : ℝ)) (hℓ : 0 ≤ ℓ) (hM : 1 ≤ M)
    (x : Point 2) (g : SpinGroup 3) (i : Index k M) :
    ‖center k ℓ x g i.val‖ ≤ 1 + ℓ * (100 * M) := by
  rw [center]
  refine (norm_add_le _ _).trans (add_le_add (Root.norm_offset_le x) ?_)
  rw [norm_smul, Real.norm_of_nonneg hℓ]
  exact mul_le_mul_of_nonneg_left ((Scaling.Collision.norm_le_radius _).trans
    ((radial hk hM i g).mp i.property)) hℓ

theorem weight_mem (W : Window) (ν : Law)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (x : Point 2) (g : SpinGroup 3)
    (i : Index k M) (u : ℝ) (b : Option Posterior.Axis) {v : Site}
    (hv : W.weight ν k ℓ g u (center k ℓ x g i) b v ≠ 0) : v ∈ box (reach ℓ M) := by
  rw [mem_box_norm, ← norm_embed]
  refine le_trans ?_ (Nat.le_ceil _)
  refine (norm_le_norm_sub_add _ (center k ℓ x g i)).trans ?_
  have ht := center_bound (by linarith : 1 ≤ (k : ℝ)) (by linarith : 0 ≤ ℓ) hM x g i
  nlinarith [W.weight_support hk hℓ hv]

end Net

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
