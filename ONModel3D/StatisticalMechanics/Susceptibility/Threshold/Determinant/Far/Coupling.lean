module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Reflection
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ground

/-! The overlap of the fixed exterior pair with the oriented first
scalar is positive. Its value depends only on the primary law and is
the same for all its strong lattice realizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar.Scaling Thermal
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (flow UnitRadius)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)
open Uniqueness.Rank.Radial.Angular.Level (front centered_iff)
open Uniqueness.Rank.Radial.Wall (four)
open Uniqueness.Rank.Radial.Wall.Read (gain Realization)
open Infrared.Channel (ground)
open Infrared.Correlation (outer)
open Dose.Recovery (candidate)
open Threshold.Unit (epsilon)
open scoped InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem coupling (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (g : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q))
    (hP : Collision.HasProducts Q) :
    ∃ b > (0:ℝ), ∀ {ρ : ℝ} {v : Bond.Magnetic Q},
      Realization Q (dimension f Q) ρ v (epsilon g (candidate f Q)) →
        ⟪v,Bond.dipole outer hP⟫_ℝ = b := by
  let K := normalizedKernel Q
  let Δ := dimension f Q
  let e := candidate f Q
  let x := epsilon g e
  let y := flow (magneticExtension K) Δ four.val⁻¹ x
  have hm := primary_system hν hS hf hQ
  obtain ⟨_,hl⟩ := Primary.level hν hS hf hQ g
  have hh : x ∈ front K Δ e := by
    rw [show front K Δ e = ℝ ∙ ground g e from (Primary.line hν hS hf hQ g).2.1]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hu : UnitRadius four.val⁻¹ := ⟨by norm_num [four],by norm_num [four]⟩
  have hy : 0 < Infrared.Wedge.window K Δ y := by
    obtain ⟨b,hb,h⟩ := Infrared.Wedge.window_value hl
    have he : y = (four.val⁻¹)^e • x := hl.eigen_smul _ _ hu
    rw [he,h ((four.val⁻¹)^e • x) (Submodule.smul_mem _ _ hh.2),real_inner_smul_left]
    unfold x epsilon
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hn := norm_pos_iff.mpr hl.nonzero
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hu.1 _)
      (mul_pos (inv_pos.mpr hn) (sq_pos_of_pos hn))) hb
  have hg : 0 < gain Q := hm.positive
  refine ⟨(2 * Infrared.Wedge.window K Δ y) / (gain Q)^2,
    div_pos (mul_pos zero_lt_two hy) (sq_pos_of_pos hg),?_⟩
  intro ρ v hv
  rw [eq_div_iff (sq_pos_of_pos hg).ne',mul_comm]
  exact reflection g hm.regular.products hP hv (centered_iff.mp hh.1).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
end
