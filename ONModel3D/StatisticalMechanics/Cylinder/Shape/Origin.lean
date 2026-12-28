module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Peak
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Ward
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! The transverse susceptibility at frequency zero is the field magnetization divided by the external field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (total)
open FixedCenter.Large (prismMap)
variable [NeZero r]

theorem fourier_zero (f : Box L r → ℝ) :
    fourier L r 0 f = ((∑ x, f x : ℝ) : ℂ) := by
  simp only [fourier_eq, phase_zero, mul_one, Complex.ofReal_sum]

theorem centered_zero (β ρ m t : ℝ) {i : Fin N} (hi : i ≠ 0) (σ : Box L r → Spin N) :
    Complex.normSq (fourier L r 0 (centered N L β ρ m r t i σ)) = total i σ ^ 2 := by
  simp only [fourier_zero, Complex.normSq_ofReal, centered, ite_eq_right hi, sub_zero,
    total, sq]

theorem spectrum_zero (L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (r : ℕ) [NeZero r] (ht : 0 < t) {i : Fin N} (hi : i ≠ 0) :
    spectrum N L β ρ m r t i 0 = magnetic N L β ρ m r t / field L ρ m t := by
  have hv := volume_pos L (NeZero.pos r)
  have hq := transverse_square β (prismMap (r * L.val) L.val) hi (field_pos L hρ hm ht)
  have hx : (∫ σ, total 0 σ ∂ensemble N L β ρ m r t) =
      volume L r * magnetic N L β ρ m r t := by
    simp only [total_eq, integral_const_mul]
    have hc : (Fintype.card (ZMod (r * L.val) × ZMod L.val × ZMod L.val) : ℝ) = volume L r :=
      card_period L r
    rw [hc]
    rfl
  simp only [spectrum, centered_zero β ρ m t hi]
  change (∫ σ, total i σ ^ 2 ∂ensemble N L β ρ m r t) =
    (∫ σ, total 0 σ ∂ensemble N L β ρ m r t) / field L ρ m t at hq
  rw [hq,hx, div_right_comm, mul_div_cancel_left₀ _ hv.ne']

theorem scaled_zero (L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (r : ℕ) [NeZero r] (ht : 0 < t) {i : Fin N} (hi : i ≠ 0) :
    scaledSpectrum N L β ρ m r t i 0 - target r t i 0 =
      (magnetic N L β ρ m r t - m) / (m * t) := by
  have hl := width_pos L
  have hw : wave r 0 = 0 := by simp [wave]
  rw [scaledSpectrum, spectrum_zero L β hρ hm r ht hi, field, target, ite_eq_right hi,
    propagator, hw, zero_add]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
