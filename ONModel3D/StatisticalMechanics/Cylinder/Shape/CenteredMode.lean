module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Block
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignDomination
import Mathlib.Tactic

/-! Center the complex Fourier coordinates by the homogeneous, axially symmetric one-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
open Excess (lower upper)
open scoped ComplexConjugate
open FixedCenter.Large.Spectrum (character transform character_add character_comm
  character_neg character_mul_conj character_zero sum_character)
open QuantumFieldTheory.SpinField.Critical.Activation (stationary_fieldLaw)
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
  (integral_fieldLaw_coord_zero integral_fieldLaw_zero_of_flip flipSites doubleFlip_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
variable {t : ℝ} {i j : Fin N} {p q : Box L r}

def mode (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (i : Fin N)
    (p : Box L r) (σ : Box L r → Spin N) :=
  transform (centered N L β ρ m r t i σ) p

omit [NeZero r] in
theorem continuous_axis (i : Fin N) (x : Box L r) :
    Continuous (fun σ : Box L r → Spin N => (σ x).val i) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem continuous_mode (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    Continuous (mode N L β ρ m r t i p) :=
  continuous_finsetSum _ fun x _ =>
    (Complex.continuous_ofReal.comp ((continuous_axis i x).sub continuous_const)).mul
      continuous_const

theorem axis_mean (β ρ m t : ℝ) (i : Fin N) (x : Box L r) :
    (∫ σ, (σ x).val i ∂ensemble N L β ρ m r t) =
      if i = 0 then magnetic N L β ρ m r t else 0 := by
  split
  · rename_i hi
    subst i
    have hs (y : Box L r) :
        (∫ σ, (σ y).val 0 ∂ensemble N L β ρ m r t) =
          ∫ σ, (σ x).val 0 ∂ensemble N L β ρ m r t := by
      simpa only [PhaseDiagram.torusShift, sub_add_cancel] using
        (stationary_fieldLaw β (prismMap (r * L.val) L.val) (0 : Fin N)
          (field L ρ m t)).integral_shift (y-x) (continuous_axis 0 x)
    have hv : 0 < (Fintype.card (Box L r):ℝ) := by exact_mod_cast Fintype.card_pos
    apply mul_left_cancel₀ hv.ne'
    rw [magnetic]
    conv_rhs => rw [← integral_const_mul]
    simp_rw [← total_eq]
    unfold total
    rw [integral_finsetSum _ (fun y _ => (continuous_axis 0 y).integrable_of_hasCompactSupport
      (.of_compactSpace _))]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rename_i hi
    exact integral_fieldLaw_coord_zero β _ _ (Ne.symm hi) x

theorem projection_deviation (β ρ m t : ℝ) (i : Fin N) (f : Box L r → ℝ)
    (σ : Box L r → Spin N) :
    centeredValue (ensemble N L β ρ m r t) (projection i f) σ =
      ∑ x, f x * centered N L β ρ m r t i σ x := by
  unfold centeredValue projection
  rw [integral_finsetSum _ (fun x _ => ((continuous_axis i x).const_mul
    (f x)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const_mul, axis_mean, centered, mul_sub, Finset.sum_sub_distrib]

theorem mode_re (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    (fun σ => (mode N L β ρ m r t i p σ).re) =
      centeredValue (ensemble N L β ρ m r t) (projection i fun x => (character p x).re) := by
  funext σ
  rw [projection_deviation]
  simp only [mode, transform, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mode_im (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    (fun σ => (mode N L β ρ m r t i p σ).im) =
      centeredValue (ensemble N L β ρ m r t) (projection i fun x => (character p x).im) := by
  funext σ
  rw [projection_deviation]
  simp only [mode, transform, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem norm_character (p x : Box L r) : ‖character p x‖ = 1 := by
  simpa only [phase, residue_represent] using phase_norm (represent L r p) x

theorem mode_spectrum (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    (∫ σ, Complex.normSq (mode N L β ρ m r t i p σ) ∂ensemble N L β ρ m r t) =
      volume L r * spectrum N L β ρ m r t i (represent L r p) := by
  rw [spectrum, mul_div_cancel₀ _ (volume_pos L (NeZero.pos r)).ne']
  simp only [fourier, residue_represent, mode]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
