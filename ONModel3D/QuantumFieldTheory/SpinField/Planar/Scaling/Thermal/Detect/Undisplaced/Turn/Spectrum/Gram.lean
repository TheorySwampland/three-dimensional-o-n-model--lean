module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! The space of one layer and its transfer operator in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Spectrum

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open StatisticalMechanics.Stiffness.Isotropy (reflected_form continuous_reindex)
open Critical.Vacuum

variable {ν : Grid.Law} {t : Fin 3}

theorem positive_real (hν : Row β ν) {m : ℤ} (hm : 0 ≤ m)
    (F : Finset (HalfWord t)) (c : HalfWord t → ℝ) :
    0 ≤ ∑ w ∈ F, ∑ z ∈ F, c w * c z * form ν m w z := by
  have h := StatisticalMechanics.Stiffness.Isotropy.reflected_form (hν.reflected.axis t (-m)) (StatisticalMechanics.Stiffness.Isotropy.continuous_reindex _)
    F (fun w σ => c w * w.read σ) (fun w => continuous_const.mul w.continuous_read)
    HalfWord.sites (fun w σ τ he => congrArg (c w * ·) (w.read_local he))
    (fun w _ x hx => (neg_nonpos.mpr hm).trans (mul_nonneg (by decide) (w.sites_safe x hx)))
  refine h.trans_eq (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_)
  rw [form, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => by ring)

theorem positive_complex (hν : Row β ν) {m : ℤ} (hm : 0 ≤ m)
    (f : HalfWord t →₀ ℂ) :
    0 ≤ (gramForm (fun w z => (form ν m w z : ℂ)) f f).re := by
  have h := add_nonneg (positive_real hν hm f.support (fun w => (f w).re))
    (positive_real hν hm f.support (fun w => (f w).im))
  simp only [gramForm, Finsupp.sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add, add_mul, Finset.sum_add_distrib]
  exact h

theorem kernel_hermitian (hν : Row β ν) (w z : HalfWord t) :
    conj (Spectrum.kernel ν z w) = Spectrum.kernel ν w z := by
  have hr := hν.reflected
  have hm := HasCubicSymmetry.axis hr.cubic hr.stationary t 0
  have hc := (w.continuous_read.comp (StatisticalMechanics.Stiffness.Isotropy.continuous_reindex (axisReflection t 0))).mul
    z.continuous_read
  have he := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [Pi.mul_apply, Function.comp_apply] at he
  have hi (σ : SpinConfiguration 2) : (σ ∘ axisReflection t 0) ∘ axisReflection t 0 = σ := by
    funext x
    apply congrArg σ
    ext i
    by_cases h : i = t <;> simp [axisReflection, h]
  rw [Spectrum.kernel, Spectrum.kernel, Complex.conj_ofReal, he]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  exact .of_forall fun σ => by simp only [hi, mul_comm]

theorem kernel_shift (hν : Row β ν) (v : Site)
    (hv : 0 ≤ v t) (hu : 0 ≤ (-axisReflection t 0 v) t) (w z : HalfWord t) :
    Spectrum.kernel ν (w.shift v hv) z = Spectrum.kernel ν w (z.shift (-axisReflection t 0 v) hu) := by
  have hm := hν.reflected.stationary (-axisReflection t 0 v)
  have hc := ((w.shift v hv).continuous_read.comp (StatisticalMechanics.Stiffness.Isotropy.continuous_reindex (axisReflection t 0))).mul
    z.continuous_read
  have he := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [Pi.mul_apply, Function.comp_apply] at he
  have hi (σ : SpinConfiguration 2) :
      moveSpin v ((moveSpin (-axisReflection t 0 v) σ) ∘ axisReflection t 0) =
      σ ∘ axisReflection t 0 := by
    funext x
    simp only [moveSpin, Function.comp_apply, axis_add, neg_add_cancel_left]
  unfold Spectrum.kernel
  apply congrArg Complex.ofReal
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [HalfWord.read_shift, hi]

def gram (hν : Row β ν) (t : Fin 3) : Gram (HalfWord t) where
  pair := Spectrum.kernel ν
  hermitian := kernel_hermitian hν
  positive f := by
    simpa only [form, neg_zero] using! positive_complex hν (le_refl (0 : ℤ)) f

theorem bounded (hν : Row β ν) (t : Fin 3) :
    Descent.Bounded (gram hν t) := by
  intro w
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ), Vacuum.Gram.inner_vector]
  change (Spectrum.kernel ν w w).re ≤ 1
  rw [Spectrum.kernel, Complex.ofReal_re]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (.of_forall ?_)).trans_eq
    (by rw [probReal_univ, one_mul])
  intro σ
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (evaluate_le _ _)).trans (evaluate_le _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Spectrum
end
