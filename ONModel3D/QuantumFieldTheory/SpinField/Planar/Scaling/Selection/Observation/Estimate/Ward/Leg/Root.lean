module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg.Product

/-! # A differentiated magnetic insertion paired with one bounded root -/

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

def append (X : Observable) (Y : Fin m → Observable) : Fin (m+1) → Observable :=
  Fin.cons X Y

theorem append_bounded (hX : IsBoundedObservable X) (hY : ∀ i, IsBoundedObservable (Y i))
    (i : Fin (m+1)) : IsBoundedObservable (append X Y i) := by
  cases i using Fin.cases
  · exact hX
  exact hY _

theorem append_support (hs : DependsOn X (box L : Set Site))
    (hY : ∀ i, DependsOn (Y i) (box L : Set Site)) (i : Fin (m+1)) :
    DependsOn (append X Y i) (box L : Set Site) := by
  cases i using Fin.cases
  · exact hs
  exact hY _

theorem append_product (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (l : Fin m → Fin 2) (x : Fin m → Site) (y : Site) :
    productWord ν (append X (spins l)) (Fin.cons y x) = moment ν l x X y := by
  unfold productWord moment
  congr 1
  funext σ
  simp only [append, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, spins, spin,
    moveConfig, add_zero]
  rfl

theorem append_advance (X : Observable) (Y : Fin m → Observable) (i : Fin m) (j : Fin 3) :
    append X (advance Y i j) = advance (append X Y) i.succ j := by
  funext a
  cases a using Fin.cases with
  | zero =>
    rw [advance,advance,Function.update_of_ne (Fin.succ_ne_zero i).symm]
    rfl
  | succ a =>
    by_cases h : a = i
    · subst a
      simp [append,advance]
    simp [append,advance,h]

theorem append_step (x : Fin m → Site) (y : Site) (i : Fin m) (j : Fin 3) :
    (Fin.cons y x : Fin (m+1) → Site) + Estimate.step i.succ j 1 =
      Fin.cons y (x + Estimate.step i j 1) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [Estimate.step]
  | succ a =>
    by_cases h : a = i
    · subst a
      simp [Estimate.step]
    simp [Estimate.step,h]

theorem Prices.root (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ApartAt (Fin.cons y x : Fin (m+1) → Site) (fun _ => L))
    (hX : IsBoundedObservable X) (hs : DependsOn X (box L : Set Site))
    (l : Fin m → Fin 2) (i : Fin m) (j : Fin 3) :
    (L:ℝ) * |moment ν l (x + Estimate.step i j 1) X y - moment ν l x X y| ≤
      A * prediction X L * (A * (B * magnet ν L))^m := by
  let Y := advance (spins l) i j
  have h₀ := spins_bounded l
  have hb := append_bounded hX (change_bounded h₀ i j)
  have hu : ∀ a, DependsOn (spins l a) (box 0 : Set Site) := fun a => spin_local (l a) 0
  have hY : ∀ a, DependsOn (Y a) (box L : Set Site) := fun a =>
    (advance_support hu i j a).mono
      (Finset.coe_subset.mpr (Critical.Cut.box_subset (by have := hp.large; omega)))
  have h := hc (fun _ => hp.large) hx hb (append_support hs hY)
  have hh : ∏ a, prediction (append X Y a) L =
      prediction X L * ∏ a, prediction (Y a) L := by
    simp only [Fin.prod_univ_succ,append,Fin.cons_zero,Fin.cons_succ]
  change |productWord ν (append X Y) (Fin.cons y x)| ≤ A^(m+1) *
    ∏ a, prediction (append X Y a) L at h
  rw [hh,show Y = advance (spins l) i j from rfl,append_advance,
    advance_product (append_bounded hX h₀),append_step,append_product,append_product] at h
  have hg : (L:ℝ) * ∏ a, prediction (Y a) L ≤ (B * magnet ν L)^m := by
    have he := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun a _ => mul_nonneg (scale_nonneg L i a) (prediction_nonneg (Y a) L))
      (fun a _ => hp.change l i j a)
    rw [Finset.prod_mul_distrib,scale_prod,Fin.prod_const] at he
    exact he
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)).trans ?_
  calc
    _ = (A^(m+1) * prediction X L) * ((L:ℝ) * ∏ a, prediction (Y a) L) := by
      unfold Y
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg
      (mul_nonneg (pow_nonneg hA.le _) (prediction_nonneg X L))).trans_eq (by
        rw [pow_succ,mul_pow]
        ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg
end
