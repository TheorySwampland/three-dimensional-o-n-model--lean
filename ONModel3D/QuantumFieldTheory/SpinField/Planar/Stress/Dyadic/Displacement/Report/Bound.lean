module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion

/-!
# Locality of a bounded-complexity magnetic polynomial
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Expansion

open Fold

variable {n : ℕ}

theorem word_properties (h : Word ν n r X) :
    Continuous X ∧ DependsOn X (box (3*r) : Set Site) := by
  obtain ⟨k,_,i,w,_,rfl⟩ := h
  constructor
  · change Continuous fun σ => (∏ j, Signal.field (box (3*r)) (w j) (i j)) σ
    simp only [Finset.prod_apply]
    exact continuous_finsetProd _ fun j _ => Signal.continuous_field (box (3*r)) (w j) (i j)
  · intro σ τ h
    simp only [Finset.prod_apply]
    exact Finset.prod_congr rfl fun j _ => Signal.field_dependsOn _ (w j) (i j) h

theorem properties (h : X ∈ polynomial ν n r) :
    Continuous X ∧ DependsOn X (box (3*r) : Set Site) := by
  obtain ⟨k,_,a,Z,_,hZ,rfl⟩ := h
  constructor
  · change Continuous fun σ => (∑ j, a j • Z j) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (word_properties (hZ j)).1
  · intro σ τ h
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) ((word_properties (hZ j)).2 h)

theorem bounded (h : X ∈ polynomial ν n r) : IsBoundedObservable X :=
  .of_continuous (properties h).1

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
