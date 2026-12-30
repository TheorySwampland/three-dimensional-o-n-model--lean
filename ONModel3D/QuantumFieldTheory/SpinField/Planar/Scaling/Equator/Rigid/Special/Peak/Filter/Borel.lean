module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Equivalence

/-! Linear combinations of bounded Borel readings pass to the actual
lattice plane. In particular the central difference is taken before
the limiting value of the plane is formed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed
open Thermal.Exclusion
open Thermal.Exclusion.Detection.Mixing (borel borel_ae)
open Thermal.Exclusion.Detection.Positive.Cross (backward)
open Thermal.Exclusion.Detection.Positive.Transfer (plane)
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (borel_sub)
open Stiffness.Markov (given)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Construction.Displacement (step)

variable {X Y : Observable}

theorem borel_smul (hX : IsBoundedObservable X) (c : ℝ) (j : ℕ) :
    borel j (c • X) = c • borel j X := by
  have h : given Detection.Positive.Transfer.law (plane j) (c • X) =ᵐ[Wall.vacuum]
      c • given Detection.Positive.Transfer.law (plane j) X := condExp_smul ..
  apply Lp.ext
  refine (borel_ae (hX.smul c) j).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [(backward j).quasiMeasurePreserving.ae h,borel_ae hX j] with σ hi he
  exact hi.trans (congrArg (c • ·) he.symm)

theorem borel_add (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (j : ℕ) :
    borel j (X + Y) = borel j X + borel j Y := by
  rw [← sub_neg_eq_add, ← neg_one_smul ℝ Y, borel_sub hX (hY.smul _),
    borel_smul hY, neg_one_smul, sub_neg_eq_add]

theorem borel_sum {ι : Type} (f : ι → Observable) (hf : ∀ i, IsBoundedObservable (f i))
    (j : ℕ) (S : Finset ι) : borel j (∑ i ∈ S, f i) = ∑ i ∈ S, borel j (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : IsBoundedObservable 0 := .of_continuous continuous_const
    simpa only [Finset.sum_empty,zero_smul] using borel_smul h 0 j
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, borel_add (hf i) (.finsetSum f hf S), ih]

theorem borel_grad (hX : IsBoundedObservable X) (s : ℝ) (i : Fin 3) (j : ℕ) :
    borel j (grad s X i) =
      (s/2) • (borel j (shift (step i) X) - borel j (shift (-step i) X)) := by
  have h (v : Site) : IsBoundedObservable (shift v X) := hX.translate v
  rw [grad_apply, borel_smul ((h _).sub (h _)), borel_sub (h _) (h _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
