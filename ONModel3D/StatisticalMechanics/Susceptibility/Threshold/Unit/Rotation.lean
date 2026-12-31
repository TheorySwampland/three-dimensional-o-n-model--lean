module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Rotation

/-! Invariance under internal rotations for a variable scalar observable.
The divisor is independent of the colors. The symmetry and the zero
vacuum component pass to every row of a common radial realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField MeasureTheory Filter
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Thermal.Bond (Observable width)
open Thermal.Bond.Single.History.Moment (DX)
open Planar.Stress.Multiple.Expansion.Window (Valid)
open Planar.Stress.Shear.Net.Window (interior_of_valid)
open Uniqueness.Rank.Radial
open Wall.Read (observation gain specimen)
open Wall.Read.Symmetry (rotated)
open Wall.Read.Word.Variable (response response_eq)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {X : Observable}

/-- The center of a scalar insertion is fixed by the entire spin group. -/
def Scalar (X : Observable) : Prop :=
  ∀ U : Spin.Frame, ∀ σ, X (rotate U.symm σ) = X σ

theorem Scalar.invariant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n)
    {m : ℕ} (g : Fin m → RealTest) (hg : Valid g) (hx : Scalar X) :
    Spin.Invariant (fun i : Spin.Color m => response ν n X
      (observation ν hS f Q Δ s ⟨⟨m,i,g⟩,interior_of_valid hg⟩ hn)) := by
  intro U i
  let Y := fun j : Spin.Color m => observation ν hS f Q Δ s
    ⟨⟨m,j,g⟩,interior_of_valid hg⟩ hn
  let Z := fun j : Spin.Color m => fun σ => X σ * Y j σ
  have hz (j) : Continuous (Z j) := X.continuous.mul (Y j).continuous
  have hY (σ) : Y i (rotate U.symm σ) = ∑ j, Spin.coefficient U i j * Y j σ := by
    let a := reciprocal n hn
    let z := probeUnit ν S f
    let ω := (z a).val • S a σ
    let w := (specimen Q Δ s ⟨⟨m,i,g⟩,interior_of_valid hg⟩).test
    change (∏ k, gain Q * ((z a).val • S a (rotate U.symm σ)) (componentTest (i k) (w k))) =
      ∑ j, Spin.coefficient U i j * ∏ k, gain Q * ω (componentTest (j k) (w k))
    have hp := Spin.product_push U ω i w
    rw [rotated hS U z,Finset.prod_mul_distrib]
    exact (congrArg ((∏ _k : Fin m, gain Q) * ·) hp).trans (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.prod_mul_distrib,mul_left_comm]
        rfl)
  have hU := (NonGaussian.Mesh.input_of_free hν).symmetric U.symm
  have he : (∫ σ, Z i σ ∂ν.toMeasure) = ∫ σ, Z i (rotate U.symm σ) ∂ν.toMeasure := by
    rw [← integral_map hU.aemeasurable (hz i).aestronglyMeasurable,hU.map_eq]
  have hi (j) := (hz j).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hm : (∫ σ, Z i σ ∂ν.toMeasure) =
      ∑ j, Spin.coefficient U i j * ∫ σ, Z j σ ∂ν.toMeasure := by
    rw [he]
    simp only [Z,hx U,hY,Finset.mul_sum,mul_left_comm (X _)]
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
    simp only [integral_const_mul]
    rfl
  change response ν n X (Y i) = ∑ j, Spin.coefficient U i j * response ν n X (Y j)
  simp only [response_eq]
  simp only [Z] at hm
  rw [hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
