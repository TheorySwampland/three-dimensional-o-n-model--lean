module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Pin

/-! Two distinct marks in the inner box are bounded by the two
diagonal marks with the same wired exterior. The loss only depends
on the scale of the inner box. -/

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

theorem point (h : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ T : ℝ, 0 < T ∧ ∀ d : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, 1 ≤ s → 100*s ≤ d →
      ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        let A := identify (freeGraph betaChi_pos.le (box N)) (oneRoot (outside (d+1) N))
        amplitude ν s * four A none none (some x) (some y) 1 ≤ T * axial ν s *
          (four A none none (some x) (some x) 1 + four A none none (some y) (some y) 1) := by
  obtain ⟨e,he,K₀,hK,L,hu⟩ := free h
  obtain ⟨K₁,hp⟩ := prices h ht he
  let K := max K₀ K₁
  have hf := factor_pos (hK.trans (le_max_left K₀ K₁))
  refine ⟨factor K * (e*C),mul_pos hf (mul_pos he h.constant_pos),fun d => ?_⟩
  filter_upwards [eventually_ge_atTop (d+1),eventually_ge_atTop (L*d)] with N hN hL
  intro s hs hd x y hx hy A
  have hsd : s ≤ d := by omega
  have hloc := hu K (le_max_left ..) s hs N ((Nat.mul_le_mul_left L hsd).trans hL)
  have hroom : ∀ u ∈ box s, 0+u ∈ box N := by
    intro u h₀
    rw [zero_add]
    exact Critical.Cut.box_subset (by omega : s ≤ N) h₀
  have heq (u) (h₀ : u ∈ box s) : (place N 0 u).val = u :=
    (place_eq hroom u h₀).trans (zero_add u)
  have hm (u) (h₀ : u ∈ box s) : (place N 0 u).val ∈ box s := by
    rw [heq u h₀]
    exact h₀
  have hr := hp K (le_max_right ..) s d N hs hd hN
  have hl := of_fixed (S := outside (d+1) N) hloc
    (fun i hi => unpinned (Critical.Cut.box_subset hsd (hm i hi)))
    (fun i hi => (hr _ _ (hm i hi) (hm i hi)).1)
    (fun i hi j hj => (hr _ _ (hm i hi) (hm j hj)).2.1)
    (fun i hi j hj => (hr _ _ (hm i hi) (hm j hj)).2.2)
  have hw := hl.pointwise hloc hx hy
  rw [show place N 0 x.val = x from Subtype.ext (heq _ hx),
    show place N 0 y.val = y from Subtype.ext (heq _ hy)] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (four_nonneg ..) (four_nonneg ..)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (level_small h hs) he.le)
    hf.le).trans_eq (by rw [mul_assoc, mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
