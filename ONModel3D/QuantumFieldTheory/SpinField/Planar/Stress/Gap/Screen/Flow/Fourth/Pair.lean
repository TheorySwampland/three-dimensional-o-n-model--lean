module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bounded
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Fourth moments from separated pairs of conditional readings
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}

namespace FourthMoment


open Finset

def farTerm (s : ℕ) (w : Site → ℝ) (x y : Site) : ℝ :=
  if dist x y ≤ 16 * (↑(3*s : ℕ) : ℝ) then 0 else w x * w y

def far (r s : ℕ) (w : Site → ℝ) : ℝ :=
  ∑ x ∈ box (2*r), ∑ y ∈ box (2*r), farTerm s w x y

theorem far_sq (r s : ℕ) (w : Site → ℝ) :
    far r s w ^ 2 ≤ ((box (2*r)).card:ℝ)^2 * far r s (fun x => (w x)^2) := by
  have hp := sq_sum_le_card_mul_sum_sq (s := box (2*r))
    (f := fun x => ∑ y ∈ box (2*r), farTerm s w x y)
  have he (x y : Site) : (farTerm s w x y)^2 = farTerm s (fun z => w z ^ 2) x y := by
    unfold farTerm
    split
    · simp
    exact mul_pow _ _ _
  refine hp.trans ?_
  rw [sq ((box (2*r)).card:ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [far, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    simpa only [he] using sq_sum_le_card_mul_sum_sq (s := box (2*r)) (f := farTerm s w x)

def nearTerm (s : ℕ) (w : Site → ℝ) (x y : Site) : ℝ :=
  if dist x y ≤ 16 * (↑(3*s : ℕ) : ℝ) then w x ^ 2 else 0

theorem first_square (r s : ℕ) (w : Site → ℝ) :
    (∑ x ∈ box (2*r), w x)^2 ≤ ((box (48*s)).card:ℝ) *
      (∑ x ∈ box (2*r), (w x)^2) + far r s w := by
  let I := box (2*r)
  let m := ((box (48*s)).card:ℝ)
  have hd (x : Site) : (∑ y ∈ I, nearTerm s w x y) ≤ m * w x ^ 2 := by
    simp only [nearTerm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (neighbors_card r s x)) (sq_nonneg _)
  have hn := Finset.sum_le_sum (s := I) fun x _ => hd x
  rw [← Finset.mul_sum] at hn
  have ht (x y : Site) : 2 * (w x * w y) ≤
      nearTerm s w x y + nearTerm s w y x + 2 * farTerm s w x y := by
    unfold nearTerm farTerm
    rw [dist_comm y x]
    split
    · nlinarith only [sq_nonneg (w x - w y)]
    · simp
  have he : (∑ x ∈ I, w x)^2 = ∑ x ∈ I, ∑ y ∈ I, w x * w y := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have hk : (∑ x ∈ I, ∑ y ∈ I, nearTerm s w y x) = ∑ x ∈ I, ∑ y ∈ I, nearTerm s w x y :=
    Finset.sum_comm
  have hh := Finset.sum_le_sum (s := I) fun x _ => Finset.sum_le_sum (s := I) fun y _ => ht x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum (a := (2:ℝ)), hk] at hh
  change (∑ x ∈ I, w x)^2 ≤ m * (∑ x ∈ I, (w x)^2) +
    ∑ x ∈ I, ∑ y ∈ I, farTerm s w x y
  rw [he]
  linarith only [hh, hn]

theorem fourth (r s : ℕ) (w : Site → ℝ) :
    (∑ x ∈ box (2*r), w x)^4 ≤
      2 * ((box (48*s)).card:ℝ)^2 * (∑ x ∈ box (2*r), (w x)^2)^2 +
      2 * ((box (2*r)).card:ℝ)^2 * far r s (fun x => w x ^ 2) := by
  let p := ((box (48*s)).card:ℝ) * ∑ x ∈ box (2*r), (w x)^2
  have hp := pow_le_pow_left₀ (sq_nonneg _) (first_square r s w) 2
  have hh : (p + far r s w)^2 ≤ 2*p^2 + 2*(far r s w)^2 := by
    nlinarith only [sq_nonneg (p - far r s w)]
  rw [show 4 = 2*2 by rfl, pow_mul]
  refine hp.trans (hh.trans ?_)
  rw [show p^2 = _ from mul_pow _ _ 2, ← mul_assoc, mul_assoc 2 (((box (2*r)).card:ℝ)^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (far_sq r s w) zero_le_two)

end FourthMoment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}

namespace FourthMoment


variable {F : Site → Observable} {U V : ℝ}

def square (F : Site → Observable) (x : Site) : Observable := magnitude 2 (F x)

def remote (r s : ℕ) (F : Site → Observable) : Observable :=
  fun σ => far r s (fun x => push x (square F x) σ)

def entry (F : Site → Observable) (s : ℕ) (x y : Site) : Observable :=
  fun σ => farTerm s (fun z => push z (square F z) σ) x y

theorem entry_bounded (hF : ∀ x, Posterior.Local (3*s) (F x)) (x y : Site) :
    IsBoundedObservable (entry F s x y) := by
  unfold entry farTerm
  by_cases h : dist x y ≤ 16 * (↑(3*s : ℕ) : ℝ)
  · simp only [ite_eq_left h]
    exact .of_continuous continuous_const
  simp only [ite_eq_right h]
  exact (((hF x).magnitude 2).bounded.translate x).mul
    (((hF y).magnitude 2).bounded.translate y)

theorem remote_bounded (hF : ∀ x, Posterior.Local (3*s) (F x)) (r : ℕ) :
    IsBoundedObservable (remote r s F) := by
  rw [show remote r s F = ∑ x ∈ box (2*r), ∑ y ∈ box (2*r), entry F s x y by
    funext σ; simp only [remote, far, entry, Finset.sum_apply]]
  exact Odd.bounded_sum fun x _ => Odd.bounded_sum fun y _ => entry_bounded hF x y

theorem separated_pair (hc : Costs n C A) (hs : n ≤ s) (hr : 2*s ≤ r)
    (hF : ∀ x, Posterior.Local (3*s) (F x))
    (hU : ∀ x, normMoment (3*s) 2 (F x) ≤ U) (hx : x ∈ box (2*r)) (hy : y ∈ box (2*r))
    (hd : 16 * (↑(3*s : ℕ) : ℝ) < dist x y) :
    (∫ σ, push x (square F x) σ * push y (square F y) σ ∂(freeCube (3*r)).toMeasure) ≤
      C^2*(U*U) := by
  have hh := hc.two (by omega : n ≤ 3*s) (by omega : 2*(3*s) ≤ 3*r)
    (Cut.box_subset (by omega) hx) (Cut.box_subset (by omega) hy)
    hd ((hF x).magnitude 2) ((hF y).magnitude 2)
  have hz (u : Site) (σ : SpinConfiguration 2) : |magnitude 2 (F u) σ| = magnitude 2 (F u) σ :=
    abs_of_nonneg (sq_nonneg _)
  simp only [push, Function.comp_apply, hz] at hh
  have hu := (normMoment_nonneg _ _ _).trans (hU x)
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hU x) (hU y)
    (normMoment_nonneg _ _ _) hu) (sq_nonneg _))

theorem remote_integral (hc : Costs n C A) (hs : n ≤ s) (hr : 2*s ≤ r)
    (hF : ∀ x, Posterior.Local (3*s) (F x))
    (hU : ∀ x, normMoment (3*s) 2 (F x) ≤ U) :
    (∫ σ, remote r s F σ ∂(freeCube (3*r)).toMeasure) ≤
      ((box (2*r)).card:ℝ)^2 * (C^2*(U*U)) := by
  let I := box (2*r)
  let μ := (freeCube (3*r)).toMeasure
  have hi (x y : Site) : Integrable (entry F s x y) μ := (entry_bounded hF x y).integrable _
  have he (x : Site) (hx : x ∈ I) (y : Site) (hy : y ∈ I) :
      (∫ σ, entry F s x y σ ∂μ) ≤ C^2*(U*U) := by
    by_cases h : dist x y ≤ 16*(↑(3*s:ℕ):ℝ)
    · simp only [entry, farTerm, ite_eq_left h, integral_zero]
      exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    simp only [entry, farTerm, ite_eq_right h]
    exact separated_pair hc hs hr hF hU hx hy (lt_of_not_ge h)
  change (∫ σ, ∑ x ∈ I, ∑ y ∈ I, entry F s x y σ ∂μ) ≤ (I.card:ℝ)^2 * _
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  have hs' (x) (hx : x ∈ I) :
      (∫ σ, ∑ y ∈ I, entry F s x y σ ∂μ) ≤ I.card * (C^2*(U*U)) := by
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := I) (he x hx)
  simpa only [Finset.sum_const, nsmul_eq_mul, sq (I.card:ℝ), mul_assoc] using
    Finset.sum_le_sum hs'

theorem square_integral (hc : Costs n C A) (hs : n ≤ s) (hr : 2*s ≤ r)
    (hF : ∀ x, Posterior.Local (3*s) (F x))
    (hU : ∀ x, normMoment (3*s) 2 (F x) ≤ U)
    (hV : ∀ x, normMoment (3*s) 4 (F x) ≤ V) :
    (∫ σ, (aggregate r (square F) σ)^2 ∂(freeCube (3*r)).toMeasure) ≤
      ((box (2*r)).card:ℝ) * (((box (48*s)).card:ℝ)*(C*V) +
        ((box (2*r)).card:ℝ) * (C^2*(U*U))) := by
  have h₀ (x) : IsBoundedObservable (square F x) := ((hF x).magnitude 2).bounded
  have hb : IsBoundedObservable (fun _ => (1:ℝ)) := .of_continuous continuous_const
  have hdiag (x) (hx : x ∈ box (2*r)) :
      (∫ σ, |push x (square F x) σ|^2 * 1 ∂(freeCube (3*r)).toMeasure) ≤ C*V := by
    have hg := (hc.moment (by omega : n ≤ 3*s) (by omega : 2*(3*s) ≤ 3*r)
      (Cut.box_subset (by omega) hx) (hF x) 4).trans
        (mul_le_mul_of_nonneg_left (hV x) hc.pos.le)
    simp only [mul_one, square, push, Function.comp_apply, magnitude, abs_pow, abs_abs,
      ← pow_mul]
    exact hg
  have hv := (normMoment_nonneg _ _ _).trans (hV 0)
  have hf (x y : Site) (hx : x ∈ box (2*r)) (hy : y ∈ box (2*r))
      (hd : 16*(↑(3*s:ℕ):ℝ) < dist x y) :
      weightedPair (3*r) (push x (square F x)) (push y (square F y)) (fun _ => 1) ≤ C^2*(U*U) := by
    simpa only [weightedPair, mul_one] using separated_pair hc hs hr hF hU hx hy hd
  have hh := sum_pairs (r := r) (s := s) (F := square F) h₀ hb (mul_nonneg hc.pos.le hv) (mul_nonneg (sq_nonneg C) (mul_self_nonneg U))
    (fun x hx y hy => weightedPair_near ((h₀ x).translate x) ((h₀ y).translate y) hb
      (fun _ => zero_le_one) (hdiag x hx) (hdiag y hy))
    (fun x hx y hy hd => hf x y hx hy hd)
  simpa only [mul_one] using hh

end FourthMoment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}

namespace FourthMoment


variable {F : Site → Observable} {U V : ℝ}

def allowance (n m C U V : ℝ) :=
  2*m^2*(n*(m*(C*V)+n*(C^2*(U*U)))) + 2*n^2*(n^2*(C^2*(U*U)))

theorem sum_fourth (hc : Costs n C A) (hs : n ≤ s) (hr : 2*s ≤ r)
    (hF : ∀ x, Posterior.Local (3*s) (F x))
    (hU : ∀ x, normMoment (3*s) 2 (F x) ≤ U)
    (hV : ∀ x, normMoment (3*s) 4 (F x) ≤ V) :
    normMoment (3*r) 4 (aggregate r F) ≤
      allowance (box (2*r)).card (box (48*s)).card C U V := by
  let m := ((box (48*s)).card:ℝ)
  let p := ((box (2*r)).card:ℝ)
  let G := aggregate r F
  let D := aggregate r (square F)
  have hG : IsBoundedObservable G := aggregate_bounded (fun x => (hF x).bounded) _
  have hD : IsBoundedObservable D := aggregate_bounded
    (fun x => ((hF x).magnitude 2).bounded) _
  have hi := (Odd.bounded_pow hG 4).integrable (freeCube (3*r))
  have hj : Integrable (fun σ => (D σ)^2) (freeCube (3*r)).toMeasure := by
    simp only [sq]
    exact (hD.mul hD).integrable _
  have hk := (remote_bounded hF r).integrable (freeCube (3*r))
  have hp (σ) : |G σ|^4 ≤ 2*m^2 * (D σ)^2 + 2*p^2 * remote r s F σ := by
    have he (x : Site) : push x (square F x) σ = (push x (F x) σ)^2 := sq_abs _
    rw [show |G σ|^4 = G σ ^ 4 from by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]]
    simpa only [G, D, m, p, aggregate, Finset.sum_apply, remote, he] using!
      fourth r s (fun x => push x (F x) σ)
  have h := integral_mono hi ((hj.const_mul (2*m^2)).fun_add (hk.const_mul (2*p^2))) hp
  rw [integral_add (hj.const_mul _) (hk.const_mul _), integral_const_mul, integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (square_integral hc hs hr hF hU hV)
    (by positivity)) (mul_le_mul_of_nonneg_left (remote_integral hc hs hr hF hU)
      (by positivity)))

theorem wall_contract (hr : 0 < r) (hX : IsBoundedObservable X) :
    normMoment r 4 (wall r X) ≤ normMoment r 4 X := by
  have hh : IsBoundedObservable (fun _ => (1:ℝ)) := .of_continuous continuous_const
  have hm := power_wall (by decide : 2 ≤ 2*4) hr hX hh
    (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simpa only [power_twice, mul_one, normMoment] using hm

def Valid (V : ℝ) (r : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ a : Site → ℝ, (∀ x, |a x| ≤ 1) →
    normMoment (3*r) 4 (wall (3*r) (array r i a)) ≤ V*(r:ℝ)^4

theorem recursion (hc : Costs n C A) (hs : n ≤ s) (hr : 3*s ≤ r)
    (hU : SquareAt U s) (hV : Valid V s) (i : Fin 3) (ha : ∀ x, |a x| ≤ 1) :
    ((box s).card:ℝ)^4 * normMoment (3*r) 4 (wall (3*r) (array r i a)) ≤
      allowance (box (2*r)).card (box (48*s)).card C (U*(s:ℝ)^2) (V*(s:ℝ)^4) := by
  have hs' : 0 < s := by have := hc.lower; omega
  have hr' : 0 < 3*r := by omega
  have hf := piece_local hs' r i a
  have hp := sum_fourth hc hs (by omega : 2*s ≤ r) hf
    (fun x => hU i _ (cellWeight_le ha r x)) (fun x => hV i _ (cellWeight_le ha r x))
  have hh := wall_contract hr' (aggregate_bounded (fun x => (hf x).bounded) r)
  rw [← wall_refine hs' hr, normMoment_smul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hh
  exact hh.trans hp

end FourthMoment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
