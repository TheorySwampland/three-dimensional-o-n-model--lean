module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product

/-! Replace one local representative in a signed angular table.
The exterior test is frozen throughout. The replacement error costs
its own prediction, regardless of the sizes of the two representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.Transfer (group_bounded)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
    {X : Fin m → Stress.Fixed.Observable} {Y Z H : Stress.Fixed.Observable}
    {C M ε : ℝ}

def value (H : Stress.Fixed.Observable) (x : Fin m → Site)
    (X : Fin m → Stress.Fixed.Observable) :=
  ∫ σ, boxWord x X σ * H σ ∂(freeState betaChi).toMeasure

private theorem updated (hx : ∀ i, IsBoundedObservable (X i)) (k : Fin m)
    (hy : IsBoundedObservable Y) :
    ∀ i, IsBoundedObservable (Function.update X k Y i) := by
  intro i
  by_cases he : i = k
  · rw [he,Function.update_self]
    exact hy
  rw [Function.update_of_ne he]
  exact hx i

theorem value_sub (hx : ∀ i, IsBoundedObservable (X i)) (k : Fin m)
    (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z) (hh : IsBoundedObservable H) :
    value H x (Function.update X k Y) - value H x (Function.update X k Z) =
      value H x (Function.update X k (Y-Z)) := by
  unfold value
  have hi (W) (hw : IsBoundedObservable W) :
      Integrable (fun σ => boxWord x (Function.update X k W) σ * H σ) (freeState betaChi).toMeasure :=
    ((group_bounded (updated hx k hw) x Finset.univ).mul hh).integrable (freeState betaChi)
  rw [← integral_sub (hi _ hy) (hi _ hz)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Stress.Fixed.Gap.Compact.factor,Pi.sub_apply,sub_mul]

theorem value_smul (k : Fin m) (a : ℝ) :
    value H x (Function.update X k (a • Y)) =
      a * value H x (Function.update X k Y) := by
  unfold value
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Stress.Fixed.Gap.Compact.factor,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem value_update (hb : ExteriorBound (freeState betaChi) C) (hC : 0 < C)
    (hh : TestBound H 1) (hd : Exterior H x q) (ha : ApartAt x q) (hq : ∀ i, 2 ≤ q i)
    (hx : ∀ i, IsBoundedObservable (X i)) (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (k : Fin m) (hp : ∀ i, i ≠ k → prediction (X i) (q i) ≤ M)
    (hy : IsBoundedObservable Y) (he : DependsOn Y (box (q k) : Set Site))
    (hε : prediction Y (q k) ≤ ε) :
    |value H x (Function.update X k Y)| ≤ C^m * (ε * M^(m-1)) := by
  have hl : ∀ i, DependsOn (Function.update X k Y i) (box (q i) : Set Site) := by
    intro i
    by_cases hi : i = k
    · rw [hi,Function.update_self]
      exact he
    rw [Function.update_of_ne hi]
    exact hs i
  refine (hb hq ha (updated hx k hy) hl hh hd).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),Function.update_self]
  have hm := (Stress.Fixed.prediction_nonneg Y (q k)).trans hε
  refine mul_le_mul hε ?_ (Finset.prod_nonneg fun _ _ => Stress.Fixed.prediction_nonneg ..) hm
  refine (Finset.prod_le_prod₀ (fun _ _ => Stress.Fixed.prediction_nonneg ..)
    (fun i hi => show prediction (Function.update X k Y i) (q i) ≤ M from ?_)).trans_eq ?_
  · have hne := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hne]
    exact hp i hne
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
