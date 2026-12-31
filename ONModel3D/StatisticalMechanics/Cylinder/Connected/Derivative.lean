module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Definition
import Mathlib.Tactic

/-! Differentiating a centered mode. Freezing its two means at the base field
changes the second moment only by squares with zero derivative there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open MeasureTheory ProbabilityTheory Shape
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (character)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

variable {N L : ℕ+} {r : ℕ} [NeZero r] {X Y : (Box L r → Spin N) → ℝ}

theorem mean_deriv (β ρ m t : ℝ) (hX : Continuous X) :
    HasDerivAt (fun u => ∫ σ, X σ ∂ensemble N L β ρ m r u)
      (scaleField L ρ m * covariance X (total 0) (ensemble N L β ρ m r t)) t := by
  have h := FixedCenter.hasDerivAt_tilted_integral
    (PhaseDiagram.torusLaw N β (prismMap (r * L.val) L.val)).toMeasure
    (continuous_total (0 : Fin N) (Box L r)) hX (Shape.field L ρ m t)
  exact (h.comp t (field_deriv L ρ m t)).congr_deriv (mul_comm _ _)

theorem variance_deriv (β ρ m t : ℝ) (hX : Continuous X) :
    HasDerivAt (fun u => variance X (ensemble N L β ρ m r u))
      (scaleField L ρ m * covariance
        (fun σ => centeredValue (ensemble N L β ρ m r t) X σ ^ 2)
        (total 0) (ensemble N L β ρ m r t)) t := by
  let μ := ensemble N L β ρ m r
  let Z := centeredValue (μ t) X
  have hZ : Continuous Z := hX.sub continuous_const
  have h0 : (∫ σ, Z σ ∂μ t) = 0 := by
    unfold Z centeredValue
    rw [integral_sub (hX.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have h (u : ℝ) : variance X (μ u) =
      (∫ σ, Z σ ^ 2 ∂μ u) - (∫ σ, Z σ ∂μ u)^2 := by
    have he : variance Z (μ u) = variance X (μ u) :=
      variance_sub_const hX.aestronglyMeasurable _
    rw [← he, variance_eq_sub (hZ.memLp_of_hasCompactSupport (.of_compactSpace _))]
    rfl
  change HasDerivAt (fun u => variance X (μ u)) _ t
  simp_rw [h]
  refine ((mean_deriv β ρ m t (hZ.pow 2)).fun_sub
    ((mean_deriv β ρ m t hZ).pow 2)).congr_deriv ?_
  change (∫ σ, Z σ ∂ensemble N L β ρ m r t) = 0 at h0
  simp only [h0, Nat.reduceSub, pow_one, mul_zero, zero_mul, sub_zero]
  rfl

private theorem squares_deriv (β ρ m t : ℝ) (hX : Continuous X) (hY : Continuous Y) :
    let μ := ensemble N L β ρ m r
    let S := fun u σ => (centeredValue (μ u) X σ ^ 2 + centeredValue (μ u) Y σ ^ 2) / volume L r
    HasDerivAt (fun u => ∫ σ, S u σ ∂μ u)
      (scaleField L ρ m * covariance (S t) (total 0) (μ t)) t := by
  intro μ S
  have h (u : ℝ) : (∫ σ, S u σ ∂μ u) = (variance X (μ u) + variance Y (μ u)) / volume L r := by
    have hx : Continuous (centeredValue (μ u) X) := hX.sub continuous_const
    have hy : Continuous (centeredValue (μ u) Y) := hY.sub continuous_const
    unfold S
    rw [integral_div,integral_add (f := fun σ => centeredValue (μ u) X σ ^ 2)
        (g := fun σ => centeredValue (μ u) Y σ ^ 2) ((hx.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hy.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)),
      variance_eq_integral hX.measurable.aemeasurable, variance_eq_integral hY.measurable.aemeasurable]
    rfl
  simp_rw [h]
  refine (((variance_deriv β ρ m t hX).fun_add
    (variance_deriv β ρ m t hY)).div_const (volume L r)).congr_deriv ?_
  have hx : Continuous (centeredValue (μ t) X) := hX.sub continuous_const
  have hy : Continuous (centeredValue (μ t) Y) := hY.sub continuous_const
  unfold S
  rw [covariance_fun_div_left]
  have hadd := covariance_add_left (μ := μ t) (X := fun σ => centeredValue (μ t) X σ ^ 2)
    (Y := fun σ => centeredValue (μ t) Y σ ^ 2)
    ((hx.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hy.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_total (0 : Fin N) (Box L r)).memLp_of_hasCompactSupport (.of_compactSpace _))
  unfold μ at hadd ⊢
  rw [← mul_add, ← hadd, ← mul_div_assoc]
  rfl

theorem spectrum_deriv (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    HasDerivAt (fun u => spectrum N L β ρ m r u i (represent L r p))
      (scaleField L ρ m * covariance (Multiplier.F N L β ρ m r t i p) (total 0)
        (ensemble N L β ρ m r t)) t := by
  let X := Shape.projection i (fun x => (character p x).re)
  let Y := Shape.projection i (fun x => (character p x).im)
  have hc (f : Box L r → ℝ) : Continuous (Shape.projection i f) :=
    continuous_finsetSum _ fun x _ => (continuous_axis i x).const_mul _
  have he (u : ℝ) : Multiplier.F N L β ρ m r u i p = fun σ =>
      (centeredValue (ensemble N L β ρ m r u) X σ ^ 2 +
       centeredValue (ensemble N L β ρ m r u) Y σ ^ 2) / volume L r := by
    unfold X Y
    rw [← mode_re, ← mode_im]
    funext σ
    simp only [Multiplier.F, Complex.normSq_apply, sq]
  have h (u : ℝ) : spectrum N L β ρ m r u i (represent L r p) =
      ∫ σ, Multiplier.F N L β ρ m r u i p σ ∂ensemble N L β ρ m r u := by
    simp only [Multiplier.F, integral_div, Shape.spectrum, Shape.fourier, residue_represent, mode]
  simp_rw [h,he]
  exact squares_deriv β ρ m t (X := X) (Y := Y) (hc _) (hc _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
