module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Delay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal

/-! A single visible separated pair suffices for the fourth-moment
test at a given cluster. The delayed Laplace representation transfers
visibility to unit distance. Only the realizing sequence then enters
the sharp-box estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open NonGaussian.Threshold (axial boxDensity betaChi_pos free_at_chi)
open Equator.Rigid (line factor calibration tendsto_axial)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

namespace Crossing

theorem strict_of_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f)
    (ha : 0 < line Q 1) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
        fourthCumulant Q e g < 0 := by
  obtain ⟨n,hn,hg,hl⟩ := Equator.Law.reciprocal_cluster hν hS hf hQ
  obtain ⟨_,U,_,hU,hc⟩ := calibration hν hS hf
  have hu := tendsto_axial hν hS hf hn hg hl (m := n) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hn i)).ne').symm)
  have hb : ∀ᶠ i in atTop, (line Q 1 / U) * boxDensity ν (n i) ≤ axial ν (n i) := by
    filter_upwards [hc n hn hg, hu.eventually_const_lt (show line Q 1 < 2 * line Q 1 by
      linarith only [ha])] with i hi hi'
    have hp : 0 < factor ν S f (n i) (hn i) := sq_pos_of_pos (probeUnit ν S f _).property
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hi.2 (div_pos ha hU).le).trans
      ((div_mul_cancel₀ _ hU.ne').le.trans hi'.le)
  obtain ⟨ε,hε,hgap⟩ := Length.gap_of_axial ht (div_pos ha hU)
  have hv : Vanishing (fun i => reciprocal (n i) (hn i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
  refine Equator.strict_of_mesh_gap hν hS hf hv hl hε ?_
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hb ⊢
  let b : Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  filter_upwards [hg.eventually_ge_atTop 64,hb] with i hi hβ
  rw [reciprocal,meshRadius_reciprocal (n i) (hn i)]
  exact hgap b _ hi hβ

theorem strict_of_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f)
    {x y : Point 2} (hxy : x ≠ y) {i j : Fin 2}
    (ha : Equator.Magnetic.kernel Q 2 ![i,j] ![x,y] ≠ 0) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
        fourthCumulant Q e g < 0 := by
  obtain ⟨σ,hs,_⟩ := Equator.Rigid.axialMeasure_exists hν hS hf hQ
  have : NeZero σ := by
    refine ⟨fun hz => ha ?_⟩
    rw [Equator.Rigid.pair_line hν hS hf hQ i j hxy,
      ← hs.reads _ (Collision.radius_pos (sub_ne_zero.mpr hxy))]
    simp [Equator.Rigid.laplace,hz]
  apply strict_of_axis hν hS hf ht hQ
  rw [← hs.reads 1 one_pos]
  exact integral_exp_pos (hs.damp 1 one_pos)

end Crossing

theorem Bond.Radial.strict {Δ : ℝ} {μ : Crossing.Spectrum} (d : Bond.Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
        fourthCumulant Q e g < 0 := by
  apply Crossing.strict_of_axis hν hS hf ht hQ
  rw [d.line one_pos, Real.one_rpow]
  exact div_pos one_pos (sq_pos_of_pos d.unit.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
