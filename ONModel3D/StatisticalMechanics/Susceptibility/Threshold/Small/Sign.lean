module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

/-! A positive cosine reading, shifted by any constant, has the required
sign on the two-copy angular table. This applies to every sampled
positive magnetic dipole before its interior Gibbs update. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open MeasureTheory PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Planar.Scaling
open Thermal.Dose.Neutral.Replica (Square)
open Uniqueness.Rank.Radial.Angular
open Thermal.Bond.Single.Germ
open Critical

variable {X : Reading} {β : ℝ} {B : Lattice.DoubleAngle} {S : LatticeFamily}

theorem pair_nonpos (hβ : 0 ≤ β) (hX : Positive X) (hB : Square B) :
    Thermal.Infrared.Moving.Copy.pair (XY.freeState β) X B ≤ 0 := by
  have hc : Thermal.Infrared.center (XY.freeState β) 1 = 0 := by
    ext σ
    simp [Thermal.Infrared.center]
  have h₁ := Thermal.Infrared.Moving.Copy.center_eq (XY.freeState β) 1
  rw [hc,map_zero] at h₁
  obtain ⟨X,hX,c,rfl⟩ := hX
  rw [map_add,map_smul,← h₁,smul_zero,add_zero]
  induction hX with
  | zero => simp
  | add _ _ ih ij =>
    rw [map_add,add_apply]
    exact add_nonpos ih ij
  | smul hc _ ih =>
    rw [map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc ih
  | cosine p =>
    have he : cosine p = Response.observable (Lattice.test p) := by
      ext σ
      rw [cosine_apply,Response.observable,ContinuousMap.comp_apply,Lattice.test_apply]
      rfl
    rw [he]
    exact Thermal.Infrared.Moving.Copy.sign_test hβ p hB

theorem sample_test (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {H : Thermal.Infrared.Dipole} (hH : H.Admissible) :
    IsTest (Thermal.Infrared.sample hS z a H) := by
  rw [sample_spread hS z a hH,spread]
  refine IsTest.sum _ fun i _ => .smul (price_nonneg z a hH i) ?_
  have he : link i.1 i.2 = dipole i := by
    ext σ
    rw [link_read,dipole_apply]
  rw [he]
  exact .dipole i

theorem centered_sample (ν : Thermal.Bond.State) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) {H : Thermal.Infrared.Dipole} (hH : H.Admissible) :
    Positive (Thermal.Infrared.center ν (Thermal.Infrared.sample hS z a H)) := by
  have hc (c : ℝ) : (ContinuousMap.const _ c : Reading) = c • (1 : Reading) := by
    ext; simp
  rw [Thermal.Infrared.center,hc]
  exact (sample_test hS z a hH).center _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
