module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Active

/-! # A unit step on a magnetic leg is a difference of local readings -/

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

def spins (l : Fin m → Fin 2) : Fin m → Observable := fun i => spin (l i)

def advance (Y : Fin m → Observable) (i : Fin m) (j : Fin 3) : Fin m → Observable :=
  Function.update Y i (incr (axisStep j) (Y i))

theorem spins_bounded (l : Fin m → Fin 2) (i : Fin m) : IsBoundedObservable (spins l i) :=
  coordinate_bounded 0 _

theorem spin_product (ν : ProbabilityMeasure (SpinConfiguration 2))
    (l : Fin m → Fin 2) (x : Fin m → Site) :
    productWord ν (spins l) x = spinMoment ν l x := by
  simp only [productWord,spins,spin,moveConfig,add_zero,spinMoment]

theorem change_bounded (hY : ∀ i, IsBoundedObservable (Y i))
    (i : Fin m) (j : Fin 3) (k : Fin m) : IsBoundedObservable (advance Y i j k) := by
  by_cases h : k = i
  · subst k
    rw [advance,Function.update_self]
    exact ((hY i).translate _).sub (hY i)
  rw [advance,Function.update_of_ne h]
  exact hY k

theorem advance_apply (Y : Fin m → Observable) (x : Fin m → Site)
    (i : Fin m) (j : Fin 3) (σ : SpinConfiguration 2) :
    group (advance Y i j) x Finset.univ σ =
      group Y (x + Estimate.step i j 1) Finset.univ σ - group Y x Finset.univ σ := by
  have hi : i ∈ Finset.univ := Finset.mem_univ _
  have step_i : (x + Estimate.step i j 1) i = x i + axisStep j := by
    rw [Pi.add_apply,Estimate.step,Pi.single_eq_same]
    rfl
  have shift_i :
      moveConfig (axisStep j) (moveConfig (x i) σ) = moveConfig (x i + axisStep j) σ := by
    funext y
    simp only [moveConfig,add_assoc]
  have he : group (advance Y i j) x (Finset.univ.erase i) σ =
      group Y x (Finset.univ.erase i) σ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [advance,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hx : group Y (x + Estimate.step i j 1) (Finset.univ.erase i) σ =
      group Y x (Finset.univ.erase i) σ := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Pi.add_apply,Estimate.step,Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1,add_zero]
  unfold group at he hx ⊢
  rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ _ hi,he,hx,step_i,← sub_mul,advance,Function.update_self]
  change (Y i (moveConfig (axisStep j) (moveConfig (x i) σ)) - Y i (moveConfig (x i) σ)) * _ = _
  rw [shift_i]

theorem advance_product (hY : ∀ i, IsBoundedObservable (Y i))
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Fin m → Site)
    (i : Fin m) (j : Fin 3) :
    productWord ν (advance Y i j) x =
      productWord ν Y (x + Estimate.step i j 1) - productWord ν Y x := by
  change (∫ σ, group (advance Y i j) x Finset.univ σ ∂ν.toMeasure) = _
  simp_rw [advance_apply]
  exact integral_sub ((group_bounded hY _ _).integrable ν) ((group_bounded hY _ _).integrable ν)

theorem advance_support (hY : ∀ i, DependsOn (Y i) (box L : Set Site))
    (i : Fin m) (j : Fin 3) (k : Fin m) :
    DependsOn (advance Y i j k) (box (L+1) : Set Site) := by
  intro σ τ he
  have h₀ : Set.EqOn σ τ (box L : Set Site) := fun _ hu =>
    he _ (Critical.Cut.box_subset (Nat.le_add_right L 1) hu)
  by_cases h : k = i
  · subst k
    rw [advance,Function.update_self]
    have hg : Y i (moveConfig (axisStep j) σ) = Y i (moveConfig (axisStep j) τ) := by
      apply hY i
      intro z hz
      exact he (axisStep j + z) (by
        rw [add_comm (axisStep j) z]
        exact Construction.Displacement.add_mem hz (Construction.Displacement.step_mem j))
    exact congrArg₂ (·-·) hg (show Y i σ = Y i τ from hY i (fun _ hz => h₀ hz))
  rw [advance,Function.update_of_ne h]
  exact hY k fun _ hz => h₀ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg
end
