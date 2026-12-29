module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Test
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Rotate the lattice spins before evaluating the exterior word.
The centered heat insertion is a scalar, so it survives the same
change of variables at every lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry

open Critical Critical.Interaction MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram (bondValue_apply)
open QFTInfra.Foundation
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (interior_of_valid)
open scoped InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily}

private theorem rotated (hS : IsRawField S) (U : Spin.Frame) (Z : Spacing → Spacing)
    (a : Spacing) (σ : SpinConfiguration 2) :
    (Z a).val • S a (rotate U.symm σ) = ((Z a).val • S a σ).comp (Spin.push U) := by
  have h := (lattice_scaled hS Z) a
  apply ContinuousLinearMap.ext
  intro f
  apply (h.2 (rotate U.symm σ) f).unique
  refine (h.2 σ (Spin.push U f)).congr_fun ?_
  intro x
  have he (p) : Spin.push U f p = U (f p) := rfl
  rw [he,U.inner_map_eq_flip]
  rfl

private theorem heat_rotate (ν : Thermal.Bond.State) (U : Spin.Frame) (σ : SpinConfiguration 2) :
    Thermal.Unit.U ν 0 (rotate U σ) = Thermal.Unit.U ν 0 σ := by
  simp only [Thermal.Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,bondValue_apply,
    rotate,U.inner_map_map]

theorem response_invariant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) {n : ℕ} (hn : 0 < n)
    {m : ℕ} (g : Fin m → RealTest) (hg : Valid g) :
    Spin.Invariant (fun i : Spin.Color m => response ν n
      (observation ν hS f Q Δ s ⟨⟨m,i,g⟩,interior_of_valid hg⟩ hn)) := by
  intro U i
  let X := fun j : Spin.Color m => observation ν hS f Q Δ s
    ⟨⟨m,j,g⟩,interior_of_valid hg⟩ hn
  let Y := fun j : Spin.Color m => fun σ => Thermal.Unit.U ν 0 σ * X j σ
  have hy (j) : Continuous (Y j) := (Thermal.Unit.U ν 0).continuous.mul (X j).continuous
  have ht (σ) : X i (rotate U.symm σ) =
      ∑ j, Spin.coefficient U i j * X j σ := by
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
  change response ν n (X i) = ∑ j, Spin.coefficient U i j * response ν n (X j)
  simp only [response_eq]
  have hU := (NonGaussian.Mesh.input_of_free hν).symmetric U.symm
  have he : (∫ σ, Y i σ ∂ν.toMeasure) =
      ∫ σ, Y i (rotate U.symm σ) ∂ν.toMeasure := by
    rw [← integral_map hU.aemeasurable (hy i).aestronglyMeasurable,hU.map_eq]
  have hm : (∫ σ, Y i σ ∂ν.toMeasure) = ∑ j, Spin.coefficient U i j *
      ∫ σ, Y j σ ∂ν.toMeasure := by
    rw [he]
    have hi (j) := (hy j).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)
    simp only [Y,heat_rotate,ht,Finset.mul_sum,mul_left_comm (Thermal.Unit.U ν 0 _)]
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
    simp only [integral_const_mul]
    rfl
  simp only [Y] at hm
  rw [hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry
end
