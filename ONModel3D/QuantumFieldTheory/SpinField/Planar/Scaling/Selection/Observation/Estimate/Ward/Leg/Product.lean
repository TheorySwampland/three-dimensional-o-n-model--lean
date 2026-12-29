module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg.Price

/-! # Uniform products of the magnetic increments on separated cubes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Construction.Transfer (productWord group group_bounded)
open Construction.Displacement renaming step → axisStep
open Discrete (moment)
open Discrete.Common (spin spin_local)
open QFTInfra.LatticeMaximalCorrelation (shift incr)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveConfig
open Gap.Compact (ApartAt ProductControl)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m L : ℕ}
    {X : Observable} {Y : Fin m → Observable} {l : Fin m → Fin 2}
    {x : Fin m → Site} {y : Site} {A B : ℝ}

open Construction.Displacement (step_mem negative_mem)

variable {C : ℝ}

theorem Prices.product (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ApartAt x (fun _ => L)) (hY : ∀ i, IsBoundedObservable (Y i))
    (hs : ∀ i, DependsOn (Y i) (box L : Set Site))
    (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hd : ∀ i, q i * prediction (Y i) L ≤ B * magnet ν L) :
    (∏ i, q i) * |productWord ν Y x| ≤ (A * (B * magnet ν L))^m := by
  have h := hc (fun _ => hp.large) hx hY hs
  refine (mul_le_mul_of_nonneg_left h (Finset.prod_nonneg (fun i _ => hq i))).trans ?_
  rw [mul_left_comm,← Finset.prod_mul_distrib,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA.le _)
  simpa only [Fin.prod_const] using
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (hq i) (prediction_nonneg (Y i) L)) (fun i _ => hd i))

theorem Prices.magnetic (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ApartAt x (fun _ => L)) (l : Fin m → Fin 2) :
    |spinMoment ν l x| ≤ (A * (B * magnet ν L))^m := by
  have h := hp.product hA hc hx (spins_bounded l) (fun i => spin_local _ _)
    (fun _ => 1) (fun _ => zero_le_one) (fun i => by rw [one_mul]; exact hp.value (l i))
  simpa only [Finset.prod_const_one,one_mul,spin_product] using h

def increment (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin m → Fin 2)
    (i : Fin m) (j : Fin 3) (x : Fin m → Site) :=
  spinMoment ν l (x + Estimate.step i j 1) - spinMoment ν l x

theorem Prices.increment_le (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ApartAt x (fun _ => L)) (l : Fin m → Fin 2) (i b : Fin m) (j k : Fin 3) :
    (L:ℝ)^2 * |increment ν l i j (x + Estimate.step b k 1) - increment ν l i j x| ≤
      (A * (B * magnet ν L))^m := by
  have hS : ∀ a, DependsOn (spins l a) (box 0 : Set Site) := fun a => spin_local (l a) 0
  have hs (a) :
      DependsOn (advance (advance (spins l) i j) b k a) (box L : Set Site) :=
    (advance_support (advance_support hS i j) b k a).mono
      (Finset.coe_subset.mpr (Critical.Cut.box_subset hp.large))
  have hb := change_bounded (spins_bounded l) i j
  have h := hp.product hA hc hx (change_bounded hb b k) hs
    (fun a => scale L b a * scale L i a)
    (fun a => mul_nonneg (scale_nonneg ..) (scale_nonneg ..)) (hp.twice l i b j k)
  rw [Finset.prod_mul_distrib,scale_prod,scale_prod,← sq,advance_product hb,
    advance_product (spins_bounded l),advance_product (spins_bounded l)] at h
  simpa only [spin_product,increment] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg
end
