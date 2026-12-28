module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Product domination at bounded separation in lattice units.
The small record fits in a translated cube. Its exterior neighbors
all lie in the cube enlarged by one lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V W Λ : Finset Site}
    {c : Site} {r : ℕ} {h K : ℝ}

def nearCost (K : ℝ) : ℝ := 1 + 12 * |betaChi| * (11 * |K|)^3

theorem nearCost_pos (K : ℝ) : 0 < nearCost K := by
  unfold nearCost
  positivity

theorem near_bound (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hk : h * r ≤ K) :
    12 * |betaChi| * (neighborhood W).card ≤ nearCost K * (1/h)^3 := by
  have h1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : (r : ℝ) ≤ |K| * (1/h) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hh, mul_comm]
    exact hk.trans (le_abs_self K)
  have h3 : ((neighborhood W).card : ℝ) ≤ (11 * |K|)^3 * (1/h)^3 := by
    have hs := (neighbors hw).trans (neighbor_ball c (4*r))
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [move, card_map, PhaseDiagram.Pressure.box_card, ← mul_pow]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc]
    linarith only [h1, h2]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 12 * |betaChi|)).trans ?_
  rw [← mul_assoc, nearCost]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem disjoint_of_gap (hr : 0 < r) (hh : 0 < h)
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) : Disjoint V W := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h0 := hv x hy x hx
  rw [sub_self, norm_zero] at h0
  exact (not_le_of_gt (by positivity : 0 < h * r)) h0

theorem local_near (hν : InRegion betaChi (V ∪ W) ν)
    (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) (hk : h * r ≤ K) :
    Nonempty (Split ν V W (nearCost K * (1/h)^3)) := by
  obtain ⟨s⟩ := energy hν (disjoint_of_gap hr hh hv) subset_union_right
  exact ⟨s.raise (near_bound hr hh hw hk)⟩

theorem near (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) (hk : h * r ≤ K) :
    Nonempty (Split ν V W (nearCost K * (1/h)^3)) :=
  local_near (inRegion_of_gibbs (free_isGibbs hν) _) hr hh hw hv hk

theorem finite_near (σ : SpinConfiguration 2)
    (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) (hk : h * r ≤ K)
    (hi : neighborhood (V ∪ W) ⊆ Λ) :
    Nonempty (Split (volumeLaw betaChi Λ 0 σ) V W (nearCost K * (1/h)^3)) :=
  local_near (in_region σ hi) hr hh hw hv hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
end
