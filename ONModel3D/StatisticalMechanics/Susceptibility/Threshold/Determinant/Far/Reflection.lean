module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Component

/-! Reading the two exterior colors against the common sphere. The
radius of the physical sphere is one quarter. Placing the two exterior
legs at four times their positions cancels the shrink in the reflected
word. The gain is applied separately to both magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open QuantumFieldTheory.SpinField MeasureTheory
open Critical Critical.Interaction Planar.Scaling Thermal
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (flow)
open Planar.Stress.Multiple.Expansion.Window (width)
open Planar.Stress.Shear.Net.Window (Atom reflected interior_of_valid)
open Planar.Recovery.Layer.Match.Sphere (Row unit)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall
open Read (block gain pull reflected_value Realization)
open Infrared.Moving.Detector (pair exterior_place scaled)
open Infrared.Correlation (outer)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {Δ ρ : ℝ} {v : Bond.Magnetic Q} {V : Read.space Q Δ}

private theorem four_ge : 1 ≤ four.val := by norm_num [four]

private def color (Δ : ℝ) (j : Fin 2) : Atom :=
  ⟨((pair j).place Δ four 0).invert Δ,
    interior_of_valid ((exterior_place (Infrared.Moving.Detector.exterior j) Δ four_ge).valid Δ)⟩

private theorem cancel (Q : FieldLaw 2) (Δ : ℝ) (j : Fin 2) :
    Dual.remote Δ (block Q (color Δ j).val) = block Q (pair j) := by
  have hg : (block Q (pair j)).good := (Infrared.Moving.Detector.exterior j).good
  change ((((block Q (pair j)).shrink Δ four).invert Δ).invert Δ).shrink Δ quarter = _
  rw [Row.invert_invert (hg.shrink Δ four),Row.shrink_shrink,
    show width quarter four = unit by apply Subtype.ext; norm_num [width,quarter,four,unit],
    Row.shrink_unit]

private theorem color_read (hm : Collision.HasProducts (normalizedLaw Q)) (Δ : ℝ) (j : Fin 2) :
    ∀ᵐ ω ∂Q.toMeasure, pull Q (reflected hm Δ 0 quarter (color Δ j)) ω =
      gain Q ^ 2 * Infrared.Correlation.double outer j ω := by
  have hp := reflected_value hm (color Δ j) Δ
  rw [cancel] at hp
  filter_upwards [hp] with ω hω
  refine hω.trans ?_
  change (∏ k : Fin 2, gain Q * ω (componentTest (![j,j] k)
    (Infrared.Correlation.block outer k))) = _
  rw [Finset.prod_mul_distrib,Infrared.Correlation.word_two,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

private theorem pair_read (hm : Collision.HasProducts (normalizedLaw Q))
    (hQ : Collision.HasProducts Q) (Δ : ℝ) :
    (gain Q)^2 • Bond.dipole outer hQ =
      ∑ j : Fin 2, pull Q (reflected hm Δ 0 quarter (color Δ j)) := by
  let Y j := pull Q (reflected hm Δ 0 quarter (color Δ j))
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((gain Q)^2) (Bond.dipole outer hQ),
    (Bond.dipole_memLp outer hQ).coeFn_toLp,Lp.coeFn_finsetSum Finset.univ Y,
    ae_all_iff.mpr (color_read hm Δ)] with ω h₁ h₂ h₃ h₄
  change (_ • Bond.dipole outer hQ : Bond.Magnetic Q) ω = (∑ j, Y j) ω
  change ∀ j, Y j ω = _ at h₄
  rw [h₁,Pi.smul_apply,Bond.dipole,h₂,Infrared.Correlation.read_sum,
    h₃,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h₄ i).symm

theorem reflection (g : Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hm : Collision.HasProducts (normalizedLaw Q)) (hQ : Collision.HasProducts Q)
    (hv : Realization Q Δ ρ v V)
    (hc : ⟪V,Dose.Neutral.Dipole.vacuum (normalizedKernel Q) Δ⟫_ℝ = 0) :
    (gain Q)^2 * ⟪v,Bond.dipole outer hQ⟫_ℝ =
      2 * Infrared.Wedge.window (normalizedKernel Q) Δ
        (flow (magneticExtension (normalizedKernel Q)) Δ four.val⁻¹ V) := by
  rw [← real_inner_smul_right,pair_read hm hQ Δ,inner_sum,Fin.sum_univ_two,
    hv.represents hm (color Δ 0),hv.represents hm (color Δ 1),scaled g hc four_ge,
    mul_div_cancel₀ _ two_ne_zero]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
end
