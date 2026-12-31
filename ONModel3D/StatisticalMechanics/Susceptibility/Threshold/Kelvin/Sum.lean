module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The Kelvin atom is a finite sum of the actual real spin coordinates.
The identity therefore passes through an arbitrary linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read (gain observation)
open Equator.Rigid.Special (primaryLaws)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u s : ℕ → ℕ}
    {Q : FieldLaw 2} {z : Point 2} {r : ℝ}

open Bond.Single.Germ (sites mem_sites)
open Planar.Stress.Multiple.Expansion.Window (placeTest)
open Planar.Recovery.Layer.Match.Sphere (place_unit)

def price (a : Spacing) (g : RealTest) (v : Site) := a.val^3 * g (position a v)

variable {g : RealTest} (hg : Collision.Window g)
include hg

theorem price_nonneg (a : Spacing) (v : Site) : 0 ≤ price a g v :=
  mul_nonneg (pow_nonneg a.property.le _) (hg.2 _)

theorem price_sum (a : Spacing) : ∑ v ∈ sites a g hg, price a g v = gridMass a g := by
  refine (hasSum_sum_of_ne_finset_zero ?_).unique (gridMass_hasSum a g)
  intro v hv
  have hz : g (position a v) = 0 := not_ne_iff.mp (mt (mem_sites hg v).mpr hv)
  rw [price,hz,mul_zero]

omit hg in
theorem distance {v w : Site} {m n : ℕ} (hn : 0 < n) (he : n = 2*m)
    (hv : position (reciprocal n hn) v = z) :
    ‖w-v‖ / (m:ℝ) = 2 * dist (position (reciprocal n hn) w) z := by
  let a := reciprocal n hn
  have hs : position a w - position a v = position a (w-v) := by
    funext j
    simp [position,mul_sub]
  rw [← hv,dist_eq_norm,hs]
  have hw : ‖position a (w-v)‖ = a.val * ‖w-v‖ := norm_sample_site a _
  rw [hw]
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [a,reciprocal]
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

private theorem component (hS : IsRawField S) (a : Spacing) (σ : SpinConfiguration 2) :
    S a σ (componentTest 0 g) = ∑ v ∈ sites a g hg, price a g v * (σ v).val 0 := by
  have H : HasSum (fun v : Site => price a g v * (σ v).val 0) (S a σ (componentTest 0 g)) := by
    refine ((hS a).2 σ (componentTest 0 g)).congr_fun fun v => ?_
    rw [inner_componentTest,show (⟨1,zero_lt_one⟩ : Spacing).val = 1 from rfl,mul_one,← mul_assoc]
    rfl
  refine H.unique (hasSum_sum_of_ne_finset_zero ?_)
  intro v hv
  have hz : g (position a v) = 0 := not_ne_iff.mp (mt (mem_sites hg v).mpr hv)
  rw [price,hz,mul_zero,zero_mul]

omit hg in
theorem observation_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (hz : radius z = 1/2)
    (hr : r < 1/16) (b : Bump z r) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    let a := reciprocal n hn
    observation ν hS f Q Δ unit (atom b hz hr) hn =
      factor ν S f Q a m • ∑ v ∈ sites a _ (b.window hz hr Δ),
        price a (transform Δ b.g) v • Pairing.leg ν m v 0 := by
  intro a
  ext σ
  change (∏ _ : Fin 1, gain Q * (((probeUnit ν S f a).val • S a σ)
    (componentTest 0 (placeTest Δ unit 0 (transform Δ b.g))))) = _
  rw [Fin.prod_univ_one,place_unit]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_apply,smul_eq_mul,
    component (b.window hz hr Δ) hS,Pairing.leg_apply,Finset.mul_sum,factor]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : 0 < Pairing.unit ν m := Real.sqrt_pos.mpr (NonGaussian.Threshold.axial_pos hν m)
  field_simp
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
