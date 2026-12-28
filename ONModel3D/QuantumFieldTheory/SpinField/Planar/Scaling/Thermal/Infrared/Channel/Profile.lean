module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Exponent

/-! Agreement of the heated bottom with the exponent of the actual
strong dipole profile. Both are intrinsic to a single kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

open Dose.Neutral.Dipole (base Profile exponent shot_axis)
open Dose.Sphere.Power (Leading residual)

variable {u y : Magnetic K Δ} {q : ℝ} (h : Dose.Leg.Geometry K Δ)
include h in
theorem strong (he : 0 ≤ e) (hq : e < q) (hy : Eigen (magneticExtension K) Δ e y)
    (hn : y ≠ 0) (hr : u-y ∈ (Radial.Band (magneticExtension K) Δ q)ᗮ) :
    Leading (magneticExtension K) Δ u e y := by
  refine ⟨he,hy,?_,?_⟩
  · have hh := hr _ (band_mono hq.le hy.band)
    rw [inner_sub_right,sub_eq_zero,real_inner_self_eq_norm_sq,real_inner_comm] at hh
    exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_eq hh.symm
  have ht := (residual h.conformal h.bounded he hq hr).add_const y
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht'
  rw [map_sub,hy _ ⟨ht'.1,ht'.2.le⟩,smul_sub,inv_smul_smul₀
    (Real.rpow_pos_of_pos ht'.1 e).ne',sub_add_cancel]

variable (hS : IsRawField S) (hP : P ∈ Reheat.family S) (ht : Scales P Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel P) Δ)
    (hg : Dose.Leg.Geometry (Reheat.componentKernel P) Δ)
include hS hP ht hl hu hc

theorem profile :
    let K := Reheat.componentKernel P
    let e := bottom K Δ
    Dose.Neutral.Dipole.Profile K Δ e (((1/2:ℝ)^e) • ground hg e) := by
  intro K e
  have he : 0 < e := lt_of_lt_of_le (by linarith only [hl]) (bounds hS hP ht hl hu hc).1
  have hf : Floor K Δ e := (automatic hS hP ht hl.le hc).sup
  obtain ⟨q,hq,_,heq⟩ := isolated hS hP ht hl hu hc
  refine strong hg he.le hq ?_ (smul_ne_zero
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) e).ne' (nonzero hS hP ht hl hu hc hg)) ?_
  · intro t hu'
    rw [map_smul,ground_eigen hg he hf t hu',smul_comm]
  rw [heq,base,← shot_axis,← project hg he hf (by norm_num : (0:ℝ)<1/2) (by norm_num)]
  exact Energy.cut_perp _ _ _ _

theorem bottom_eq :
    bottom (Reheat.componentKernel P) Δ = exponent (Reheat.componentKernel P) Δ := by
  have hh := Sphere.geometry hS hP ht (by linarith) hc
  exact (Dose.Neutral.Dipole.Profile.exponent hh (profile hS hP ht hl hu hc hh)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
