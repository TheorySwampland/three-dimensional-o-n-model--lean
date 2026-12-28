module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Bubble
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square sum can be taken over any set of at most a cube's
volume, even when its centre is far from the other endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset NonGaussian Threshold StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Displacement.Report.White (translated_square)
open Thermal.Dose (pair)

def Square (ν : Scale.State) (K : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ V : Finset Site, V.card ≤ 27*d^3 → ∀ x,
    (∑ y ∈ V, pair ν x y ^ 2) ≤ K * (d:ℝ)^3 * axial ν d ^ 2

variable {ν : Scale.State} {α C K : ℝ}

theorem square (a : Scale.Growth ν α C) : ∃ K : ℝ, 0 < K ∧ Square ν K := by
  obtain ⟨H,hH,hb⟩ := bubble a
  refine ⟨H+27,by positivity,?_⟩
  intro d hd V hV x
  simp only [pair_eq a.free]
  rw [← sum_filter_add_sum_filter_not V (fun y => y-x ∈ box d),add_mul,add_mul]
  refine add_le_add ((translated_square ν (fun _ hy => (mem_filter.mp hy).2)).trans
    (hb d hd)) ?_
  let S := V.filter fun y => y-x ∉ box d
  have hc : (S.card : ℝ) ≤ 27*(d:ℝ)^3 := by
    exact_mod_cast ((card_filter_le V _).trans hV : S.card ≤ 27*d^3)
  have he (y) (hy : y ∈ S) : twoPoint ν (y-x)^2 ≤ axial ν d^2 :=
    pow_le_pow_left₀ (twoPoint_nonneg a.free _) (twoPoint_le_axial_of_notMem a.free
      (mem_filter.mp hy).2) 2
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem Square.translated (h : Square ν K) {d : ℕ} (hd : 1 ≤ d) (o x : Site) :
    (∑ y ∈ move o (box d), pair ν x y ^ 2) ≤ K * (d:ℝ)^3 * axial ν d ^ 2 := by
  refine h d hd _ ?_ x
  rw [move,card_map,Pressure.box_card,show 27 = (3:ℕ)^3 by decide,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem translated (a : Scale.Growth ν α C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∀ o y,
      (∑ x ∈ move o (box d), pair ν x y ^ 2) ≤ K * (d:ℝ)^3 * axial ν d ^ 2 := by
  obtain ⟨K,hK,h⟩ := square a
  refine ⟨K,hK,fun d hd o y => ?_⟩
  have hs (x : Site) : pair ν x y = pair ν y x := by
    rw [pair_eq a.free,pair_eq a.free,← twoPoint_neg a.free,neg_sub]
  simp only [hs]
  exact h.translated hd o y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
