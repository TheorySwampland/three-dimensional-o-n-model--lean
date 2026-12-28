module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Critical.Monomial
import Mathlib.Tactic.FinCases

/-! A product of prescribed real pairs remains nonnegative after
integration against any nonnegative function of absolute coordinates.
The sign change is performed at every vertex separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I V : Type}

def coord (c : Fin 2) (z : Circle) : ℝ := (XY.point.symm z).val c

theorem coord_point (c : Fin 2) (s : Spin 2) : coord c (XY.point s) = s.val c := by
  rw [coord, XY.point.symm_apply_apply]

theorem form_real (c : Fin 2) (z : Circle) : form false c z = (coord c z : ℂ) := by
  obtain ⟨s,rfl⟩ := XY.point.surjective z
  rw [coord_point]
  fin_cases c <;> norm_num [form, a, b, XY.re, XY.im, ← IntegerCharge.Growth.phase_eq, phase] <;> rfl

theorem coord_cont (c : Fin 2) : Continuous (coord c) :=
  (Complex.continuous_re.comp (form_cont false c)).congr fun z => by simp [form_real]

variable [Fintype I]

def realWord (d : I → Fin 2) (p q : I → V) (z : Config V) :=
  ∏ i, coord (d i) (z (p i)) * coord (d i) (z (q i))

theorem continuous_realWord (d : I → Fin 2) (p q : I → V) : Continuous (realWord d p q) :=
  continuous_finsetProd _ fun i _ =>
    ((coord_cont (d i)).comp (continuous_apply (p i))).mul
      ((coord_cont (d i)).comp (continuous_apply (q i)))

theorem word_cast (d : I → Fin 2) (p q : I → V) (z : Config V) :
    (∏ i, pair false (d i) (p i) (q i)) z = (realWord d p q z : ℂ) := by
  simp only [ContinuousMap.prod_apply, pair_apply, dual_real, form_real, realWord,
    Complex.ofReal_prod, Complex.ofReal_mul]
  simp [weight,size]

variable [Fintype V]

theorem weighted_nonneg (d : I → Fin 2) (p q : I → V) (H : Config V → ℝ)
    (hH : ∀ z, 0 ≤ H z)
    (he : ∀ z w, (∀ x c, |coord c (z x)| = |coord c (w x)|) → H z = H w) :
    0 ≤ ∫ z, H z * realWord d p q z ∂XY.product V := by
  rw [← (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding]
  let W η := realWord d p q (XY.points V η)
  have hw (η : V → Spin 2) :
      W η = ∏ i, (η (p i)).val (d i) * (η (q i)).val (d i) := by
    unfold W realWord
    exact prod_congr rfl fun i _ => congrArg₂ (· * ·) (coord_point _ _) (coord_point _ _)
  by_cases h : ∀ η, 0 ≤ W η
  · exact integral_nonneg fun η => mul_nonneg (hH _) (h η)
  push Not at h
  obtain ⟨ξ,hξ⟩ := h
  let U (x : V) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
    LinearIsometryEquiv.piLpCongrRight 2 fun c => Critical.signFlip ((ξ x).val c)
  let R : (V → Spin 2) ≃ₜ (V → Spin 2) := Homeomorph.piCongrRight fun x => rotateSpin (U x)
  have hr : MeasurePreserving R (spinProduct 2 V) (spinProduct 2 V) :=
    measurePreserving_pi (fun _ : V => sphereLaw 2) (fun _ => sphereLaw 2)
      (f := fun x => rotateSpin (U x)) (fun x => rotateSpin_measurePreserving (U x))
  have hv (η : V → Spin 2) (x : V) (c : Fin 2) :
      (R η x).val c = Critical.signFlip ((ξ x).val c) ((η x).val c) := rfl
  have hi (η : V → Spin 2) : H (XY.points V (R η)) = H (XY.points V η) := by
    refine he _ _ fun x c => ?_
    change |coord c (XY.point (R η x))| = |coord c (XY.point (η x))|
    rw [coord_point, coord_point, hv, Critical.signFlip_apply]
    split <;> simp
  let s (x : V) (c : Fin 2) := if (ξ x).val c < 0 then (-1 : ℝ) else 1
  let a := ∏ i, s (p i) (d i) * s (q i) (d i)
  have hm (η : V → Spin 2) : W (R η) = a * W η := by
    rw [hw, hw, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hv,hv,Critical.signFlip_apply,Critical.signFlip_apply]
    exact mul_mul_mul_comm ..
  have ha : a = -1 := by
    apply mul_right_cancel₀ hξ.ne
    rw [← hm, neg_one_mul, ← abs_of_neg hξ]
    simp only [hw, hv, Critical.signFlip_self, Finset.abs_prod, abs_mul]
  have ht := hr.integral_comp R.measurableEmbedding (fun η => H (XY.points V η) * W η)
  simp only [hi, hm, ha, neg_one_mul, mul_neg, integral_neg] at ht
  exact (eq_zero_of_neg_eq ht).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
