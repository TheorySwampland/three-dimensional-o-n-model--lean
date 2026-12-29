module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

/-! Positive real dipole windows are finite nonnegative sums of
angle differences at the original lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Bond.Single.Germ
open Thermal.Dose.Neutral
open Angular.Lattice (Angle DoubleAngle)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {H : Thermal.Infrared.Dipole}

namespace Family

def charge (x y : Site) : XY.Charge Site := XY.evaluation x / XY.evaluation y

def dipole (z : Spacing → Spacing) (a : Spacing) (H : Thermal.Infrared.Dipole)
    (hH : H.Admissible) : Angle :=
  ∑ j ∈ supportPair a hH, Thermal.Bond.Single.Germ.price z a H j • Lattice.test (charge j.1 j.2)

def center (ν : Thermal.Bond.State) (b : Angle) : Angle :=
  b - ContinuousMap.const _ (∫ σ, observable b σ ∂ν.toMeasure)

theorem observable_dipole (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hH : H.Admissible) : observable (dipole z a H hH) = Thermal.Infrared.sample hS z a H := by
  rw [sample_spread hS z a hH,spread]
  ext σ
  simp only [observable,ContinuousMap.comp_apply,dipole,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Lattice.test_apply,link_read,XY.inner_eq]
  rfl

theorem observable_center (ν : Thermal.Bond.State) (a : Angle) :
    observable (center ν a) = Thermal.Infrared.center ν (observable a) := by
  ext σ
  simp only [center,observable,Thermal.Infrared.center,ContinuousMap.comp_apply,
    ContinuousMap.sub_apply,ContinuousMap.const_apply]

theorem observable_smul (c : ℝ) (a : Angle) : observable (c • a) = c • observable a := by
  ext σ
  simp only [observable,ContinuousMap.comp_apply,ContinuousMap.smul_apply]

private theorem cut_apply (a : Angle) (z : (Site → Circle) × (Site → Circle)) :
    cut a z = (Real.sqrt 2)⁻¹ * (a z.2-a z.1) := by
  simp only [cut,ContinuousMap.smul_apply,ContinuousMap.sub_apply,Lattice.tensor_apply,
    ContinuousMap.one_apply,one_mul,mul_one,smul_eq_mul]

private theorem cut_center (ν : Thermal.Bond.State) (a : Angle) : cut (center ν a) = cut a := by
  ext z
  simp only [cut_apply,center,ContinuousMap.sub_apply,ContinuousMap.const_apply]
  ring

private theorem cut_smul (c : ℝ) (a : Angle) : cut (c • a) = c • cut a := by
  ext z
  simp only [cut_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

private theorem cut_sum {ι : Type} (T : Finset ι) (a : ι → Angle) :
    cut (∑ i ∈ T, a i) = ∑ i ∈ T, cut (a i) := by
  ext z
  simp only [cut_apply,ContinuousMap.sum_apply]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]

private theorem square_test (x y : Site) :
    Replica.Square (-(cut (Lattice.test (charge x y)))) := by
  have h : -(cut (Lattice.test (charge x y))) =
      (2*(Real.sqrt 2)⁻¹) • Replica.difference (charge x y) := by
    ext z
    simp only [cut_apply,ContinuousMap.neg_apply,ContinuousMap.smul_apply,
      Replica.difference,ContinuousMap.coe_mk,Lattice.test,smul_eq_mul]
    ring
  rw [h]
  exact Lattice.square_scale (Replica.square_difference _) (by positivity)

theorem nonpos (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing) (a : Spacing)
    (hH : H.Admissible) {c : ℝ} (hc : 0 ≤ c) {B : DoubleAngle} (hB : Replica.Square B) :
    readPair ν (c • center ν (dipole z a H hH)) B ≤ 0 := by
  rw [readPair_apply,cut_smul,cut_center,dipole,cut_sum,smul_mul_assoc,Finset.sum_mul,
    ← averageMap_apply,map_smul,map_sum,smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hc
  refine Finset.sum_nonpos fun i hi => ?_
  rw [cut_smul,smul_mul_assoc,map_smul,smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (price_nonneg z a hH i)
  have h := Lattice.square hν ((square_test i.1 i.2).mul hB)
  rwa [neg_mul,← averageMap_apply,map_neg,neg_nonneg] at h

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
