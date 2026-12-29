module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Smear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample

/-! Expand an actual pair into a finite nonnegative sum of true spin dipoles.
Both magnetic factors carry their own cell volume and probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Infrared (Dipole)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Stress.Fixed.Construction (finite_position_support)

def sites (a : Spacing) (g : RealTest) (hg : Collision.Window g) : Finset Site :=
  (finite_position_support a hg.1).toFinset

theorem mem_sites {a : Spacing} {g : RealTest} (hg : Collision.Window g) (x : Site) :
    x ∈ sites a g hg ↔ g (latticePoint a.val x) ≠ 0 := by
  rw [sites,Set.Finite.mem_toFinset]
  rfl

def legWeight (z : Spacing → Spacing) (a : Spacing) (g : RealTest) (x : Site) :=
  a.val^3 * (z a).val * g (latticePoint a.val x)

theorem leg_nonneg (z : Spacing → Spacing) (a : Spacing) {g : RealTest} (hg : Collision.Window g) (x : Site) :
    0 ≤ legWeight z a g x :=
  mul_nonneg (mul_pos (pow_pos a.property _) (z a).property).le (hg.2 _)

theorem magnetic_finset (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {g : RealTest} (hg : Collision.Window g) (σ : SpinConfiguration 2) :
    magnetic ((z a).val • S a σ) g =
      ∑ x ∈ sites a g hg, (legWeight z a g x : ℂ) * (XY.point (σ x) : ℂ) := by
  refine (Collision.hasSum_magnetic hS z a σ g).unique (hasSum_sum_of_ne_finset_zero ?_)
  intro x hx
  have he := not_ne_iff.mp (mt (mem_sites hg x).mpr hx)
  rw [he,mul_zero,Complex.ofReal_zero,zero_mul]

def supportPair (a : Spacing) {H : Infrared.Dipole} (ha : H.Admissible) :=
  sites a H.1 ha.1 ×ˢ sites a H.2 ha.2

def price (z : Spacing → Spacing) (a : Spacing) (H : Infrared.Dipole) (i : Site × Site) :=
  legWeight z a H.1 i.1 * legWeight z a H.2 i.2

theorem price_nonneg (z : Spacing → Spacing) (a : Spacing) {H : Infrared.Dipole} (ha : H.Admissible)
    (i : Site × Site) : 0 ≤ price z a H i :=
  mul_nonneg (leg_nonneg _ _ ha.1 _) (leg_nonneg _ _ ha.2 _)

def budget (z : Spacing → Spacing) (a : Spacing) {H : Infrared.Dipole} (ha : H.Admissible) :=
  ∑ i ∈ supportPair a ha, price z a H i

theorem budget_nonneg (z : Spacing → Spacing) (a : Spacing) {H : Infrared.Dipole} (ha : H.Admissible) :
    0 ≤ budget z a ha := Finset.sum_nonneg fun _ _ => price_nonneg _ _ ha _

theorem sample_spread (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {H : Infrared.Dipole} (ha : H.Admissible) :
    Infrared.sample hS z a H = spread (supportPair a ha) Prod.fst Prod.snd (price z a H) := by
  apply ContinuousMap.ext
  intro σ
  simp only [Infrared.sample,ContinuousMap.coe_mk,Infrared.Dipole.read,magnetic_finset hS z a ha.1,
    magnetic_finset hS z a ha.2,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,spread,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,supportPair,
    Finset.sum_product,price,link_read,XY.inner_eq,div_eq_mul_inv,XY.re,Circle.coe_mul,Circle.coe_inv_eq_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
