module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Separated windows of the actual variance-normalized subsequence.
The crossed pair has a bound independent of the inner window radius.
The same-side pair scales by the precise field dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word

open Critical Critical.Interaction NonGaussian Filter Collision MeasureTheory QFTInfra.Foundation
open FirstZero (Label)
open Infrared (resize resize_apply window_resize)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)

variable {μ : FieldLaw 2} {Δ r : ℝ}

structure Estimates (μ : FieldLaw 2) : Prop extends Source μ where
  symmetry : OrthogonalLaw μ
  separated : ∃ C : ℝ, ∀ f g : Label,
    (∀ x y, f.val x ≠ 0 → g.val y ≠ 0 → 1/2 ≤ dist x y) →
    pair μ f.val g.val ≤ C * ((∫ x, f.val x) * (∫ y, g.val y))

theorem Estimates.of_lattice {ν : State} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun i => law ν S (varianceUnit ν hg) (a i)) μ) :
    Estimates μ where
  toSource := Source.subsequence hν hS (z := fun _ => varianceUnit ν hg) hl
  symmetry := orthogonal_of_tendsto hl.1 (fun _ => orthogonal_law hν hS _ _)
  separated := by
    let d : ℝ := 1/2
    obtain ⟨hr,hs,_⟩ := Threshold.reflected hν
    refine ⟨2 * (gridDecayConstant * (d⁻¹ ^ 3 + d⁻¹)), fun f g he => ?_⟩
    rw [pair, mul_assoc]
    exact mul_le_mul_of_nonneg_left (windowPair_le hr hs (lattice_scaled hS (varianceUnit ν hg))
      ha hl 0 f.property.2 g.property.2 (by norm_num : (0:ℝ) < 1/2) he) zero_le_two

theorem Estimates.pair_real (h : Estimates μ) (f g : RealTest) :
    (moment μ [f] [g]).re = pair μ f g := by
  rw [moment_singleton, magnetic_pair_of_orthogonal h.symmetry h.regular.products,
    Complex.ofReal_re]

theorem resize_mass (f : RealTest) (hr : 0 < r) :
    (∫ x, resize f r x) = ∫ x, f x := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp_rw [resize_apply f hr]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r⁻¹
    (hR := (inv_pos.mpr hr).le), hd, smul_eq_mul, inv_pow, inv_inv,
    inv_mul_cancel_left₀ (by positivity)]

theorem resize_pair (hs : Scales μ Δ) (f g : RealTest) (hr : 0 < r) :
    r^Δ * r^Δ * pair μ (resize f r) (resize g r) = pair μ f g := by
  let d : Spacing := ⟨r⁻¹, inv_pos.mpr hr⟩
  have he (u : RealTest) : resize u r = Radial.density d u := by
    simp only [resize, dite_eq_left hr, Radial.density, d, inv_pow]
  rw [he, he, Radial.pair_density hs, ← Real.rpow_add hr, ← two_mul]
  change _ * ((r⁻¹) ^ (2*Δ) * _) = _
  rw [Real.inv_rpow hr.le, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']

theorem apart {f g : Label}
    (hf : ∀ x, f.val x ≠ 0 → ‖x‖ ≤ 1) (hg : ∀ x, g.val x ≠ 0 → 1 ≤ ‖x‖)
    (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∀ x y, resize f.val r x ≠ 0 → g.val y ≠ 0 → 1/2 ≤ dist x y := by
  intro x y hx hy
  have hu : f.val (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [resize_apply _ hr, h, mul_zero])
  have hb := hf _ hu
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one] at hb
  rw [dist_comm, dist_eq_norm]
  exact le_trans (by linarith only [hg y hy, hb, hr'] : 1/2 ≤ ‖y‖ - ‖x‖) (norm_sub_norm_le _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
