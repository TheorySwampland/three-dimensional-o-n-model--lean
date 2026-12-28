module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex
import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Mixing
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis

/-! Reflect the ordinary and the double charge in the same plane of
the positive-field state. In the resulting bound for the second harmonic
one factor of the ordinary correlation cancels against the triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open FixedCenter.Large.Plane (re_point im_point)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Average.Rotor (X Y)
open scoped ComplexConjugate InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h : ℝ}

private def spin (x : Site) (σ : SpinConfiguration 2) : ℂ := (XY.point (σ x) : ℂ)

private theorem continuous_spin (x : Site) : Continuous (spin x) :=
  continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))

private theorem leg_eq (h : ℝ) (x : Site) :
    leg h x = ∫ σ, (spin 0 σ ^ 2 * conj (spin x σ)).re ∂(state h).toMeasure := by
  rw [leg_integral]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [second,Probe.charge_pair,sq,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im]
  have hr (y : Site) : (spin y σ).re = (σ y).val 0 := re_point _
  have hi (y : Site) : (spin y σ).im = (σ y).val 1 := im_point _
  simp only [hr,hi,X,Y]
  ring

private theorem mirror_charge (h : ℝ) (x : Site) :
    (∫ σ, (spin 0 σ ^ 2 * conj (spin x σ ^ 2)).re ∂(state h).toMeasure) =
      Charge.kernel (state h) x := by
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [XY.re,div_pow,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Circle.coe_pow,Circle.coe_pow]
  unfold spin
  rw [Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_re,
    Complex.conj_im,Complex.conj_im]
  ring

private theorem mirror_ordinary (h : ℝ) (x : Site) :
    (∫ σ, (spin x σ * conj (spin 0 σ)).re ∂(state h).toMeasure) =
      twoPoint (state h) x := by
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [real_inner_comm,XY.inner_eq,XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
  rfl

theorem leg_sq (hh : 0 < h) (r : ℕ) :
    leg h (Pi.single 0 (r : ℤ)) ^ 2 ≤
      Charge.axial (state h) r * axial (state h) r := by
  let x : Site := Pi.single 0 (r : ℤ)
  let n := Normal.axis 0
  have hr := Kernel.reflected (N := 2) (by decide) betaChi_pos hh 0
  have hm : n.mirror r 0 = x := Decay.Growth.axis_mirror_zero 0 r
  have hm' : n.mirror r x = 0 := by
    rw [← hm]
    exact n.mirror_involutive _ _
  have hl : {(0 : Site)} ⊆ {z | n.ht z ≤ (r : ℤ)} := by
    simp only [Set.singleton_subset_iff,Set.mem_ofPred_eq,map_zero,Int.natCast_nonneg]
  have hu : {x} ⊆ {z | (r : ℤ) ≤ n.ht z} := by
    simp only [Set.singleton_subset_iff,Set.mem_ofPred_eq,n,Normal.axis_ht,x,Pi.single_eq_same]
    omega
  have ht := Dipole.Reflection.complex_sq_le (ν := state h) hr n (le_refl (r : ℤ))
    (Set.finite_singleton 0) hl (Set.finite_singleton x) hu
    (F := fun σ => spin 0 σ ^ 2) (G := spin x) ((continuous_spin 0).pow 2)
    (fun σ τ he => by unfold spin; rw [he (show (0 : Site) ∈ {(0 : Site)} from rfl)])
    (continuous_spin x) (fun σ τ he => by unfold spin; rw [he (show x ∈ {x} from rfl)])
  have he (z : Site) (σ : SpinConfiguration 2) :
      spin z (σ ∘ n.mirror r) = spin (n.mirror r z) σ := rfl
  simp only [he,hm,hm',mirror_charge,mirror_ordinary,← leg_eq] at ht
  exact ht

/-- The charge-two upper calibration now requires only an upper bound
on the neutral charge-two correlation in this field. -/
theorem harmonic_sq (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (r : ℕ) :
    harmonic h ^ 2 * axial ν r ≤ 4 * magnet h ^ 2 * Charge.axial (state h) r := by
  let x : Site := Pi.single 0 (r : ℤ)
  have hg : 0 < axial (state h) r := (axial_pos hν r).trans_le (free_le_field hν hh x)
  have ht : harmonic h * axial (state h) r ≤ 2 * magnet h * leg h x :=
    (field_comparison hh x).1
  have he := pow_le_pow_left₀ (mul_pos (harmonic_pos hh) hg).le ht 2
  rw [mul_pow,mul_pow,mul_pow] at he
  refine (mul_le_mul_of_nonneg_left (free_le_field hν hh x)
    (sq_nonneg (harmonic h))).trans ?_
  apply le_of_mul_le_mul_right _ hg
  change harmonic h ^ 2 * axial (state h) r * axial (state h) r ≤ _
  rw [mul_assoc,← sq]
  exact he.trans ((mul_le_mul_of_nonneg_left (leg_sq hh r) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
