module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Point

/-! Reduction to the aligned twice-charged reading at one point.
The lower cutoff for the ambient volume works simultaneously for
every inner radius and every pair of points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open StatisticalMechanics PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Thermal.Length.Arrival (four four_nonneg place place_eq)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Plan.Scale

variable {ν : State} {α C : ℝ}

theorem of_double (h : Growth ν α C) (ht : Current.BoundedTwist)
    (hd : ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), x.val ∈ box (d/8) →
        four (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N)))
          none none (some x) (some x) 1 ≤ K * amplitude ν d) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, 1 ≤ s → 100*s ≤ d → ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        four (identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N)))
          none none (some x) (some y) 1 ≤ A * axial ν s * (amplitude ν d / amplitude ν s) := by
  obtain ⟨K,hK,hg⟩ := hd
  obtain ⟨T,hT,hp⟩ := point h ht
  refine ⟨2*T*K,by positivity,fun d hd => ?_⟩
  filter_upwards [hg d hd,hp d] with N hN hM
  intro s hs hsd x y hx hy
  have hi := Critical.Cut.box_subset (by omega : s ≤ d/8)
  have hr := add_le_add (hN x (hi hx)) (hN y (hi hy))
  have hu := (hM s hs hsd x y hx hy).trans
    (mul_le_mul_of_nonneg_left hr (mul_pos hT (axial_pos h.free _)).le)
  rw [← mul_div_assoc, le_div_iff₀ (amplitude_pos h.free _), mul_comm]
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
