module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Transport from an arbitrary geometric axis to the third one

The change of axis takes place only on a finite stable level. The
linear equivalence is extended to the ambient algebraic tower without
choosing a norm there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {m : ℕ} {z : Space}

def along (A : Action E) (z : Space) : Module.End ℝ E :=
  z 0 • A.T 0 + z 1 • A.T 1 + z 2 • A.T 2

theorem along_basis (A : Action E) (i : Fin 3) : along A (basis i) = A.T i := by
  fin_cases i <;> norm_num [along,basis,PiLp.single_apply]

theorem along_face (A : Action E) :
    along A face = (Real.sqrt 2)⁻¹ • (A.T 0 + A.T 1) := by
  norm_num [along,face,basis,PiLp.single_apply,smul_add]

theorem along_mem (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (z : Space)
    (y : E) (hy : y ∈ V) : along A z y ∈ V :=
  V.add_mem (V.add_mem (V.smul_mem _ (hv 0 y hy)) (V.smul_mem _ (hv 1 y hy)))
    (V.smul_mem _ (hv 2 y hy))

private theorem direction (hz : ‖z‖ = 1) :
    ∃ t a b : ℝ, Real.cos t = z 2 ∧ Real.sin t * a = z 0 ∧
      Real.sin t * b = z 1 ∧ a^2 + b^2 = 1 := by
  have hs : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
    have he : ‖z‖^2 = (1:ℝ) := by rw [hz,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at he
    exact he
  let t := Real.arccos (z 2)
  have hc : Real.cos t = z 2 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)])
      (by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)])
  have he : z 0^2 + z 1^2 = Real.sin t ^ 2 := by
    have hh := Real.sin_sq_add_cos_sq t
    rw [hc] at hh
    linarith
  by_cases h : Real.sin t = 0
  · rw [h] at he
    exact ⟨t,1,0,hc,by nlinarith [sq_nonneg (z 1)],by nlinarith [sq_nonneg (z 0)],
      by norm_num⟩
  · refine ⟨t,z 0 / Real.sin t,z 1 / Real.sin t,hc,mul_div_cancel₀ _ h,
      mul_div_cancel₀ _ h,?_⟩
    rw [div_pow,div_pow,← add_div,he,div_self (pow_ne_zero _ h)]

theorem carry_axis (h : A.Law) (hb : Grading.Positive B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hz : ‖z‖ = 1) :
    Carries V (along A z) (A.T 2) := by
  obtain ⟨t,a,b,hc,ha,hb',he⟩ := direction hz
  let D := b • A.T 0 - a • A.T 1
  let Y := a • A.T 0 + b • A.T 1
  have hd (y : E) (hy : y ∈ V) : D y ∈ V :=
    V.sub_mem (V.smul_mem _ (hv 0 _ hy)) (V.smul_mem _ (hv 1 _ hy))
  have hy (y : E) (hy : y ∈ V) : Y y ∈ V :=
    V.add_mem (V.smul_mem _ (hv 0 _ hy)) (V.smul_mem _ (hv 1 _ hy))
  have h₁ (y : E) : D (A.T 2 y) - A.T 2 (D y) = Y y := by
    have h₀ := h.bracket 0 2 y
    have h₁ := h.bracket 1 2 y
    simp only [Grading.Action.M,LinearMap.neg_apply,neg_neg] at h₀ h₁
    simp only [D,Y,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_smul]
    linear_combination (norm := module) b • h₀ - a • h₁
  have h₂ (y : E) : D (Y y) - Y (D y) = -A.T 2 y := by
    have h₀ : A.T 0 (A.T 1 y) - A.T 1 (A.T 0 y) = -A.T 2 y := h.bracket 0 1 y
    simp only [D,Y,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul]
    linear_combination (norm := module) (a^2+b^2) • h₀ - he • A.T 2 y
  have hh := rotate_axis hb hd (hv 2) hy h₁ h₂ t
  unfold Y at hh
  rw [hc,smul_add,smul_smul,smul_smul,ha,hb',add_comm] at hh
  exact hh

theorem carry_rotor (h : A.Law) (hb : Grading.Positive B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V) (hz : ‖z‖ = 1) (hm : m ≤ 4) :
    ∃ D : E ≃ₗ[ℝ] E, ∀ x ∈ V, D x ∈ V ∧ D (along A z x) = A.T 2 (D x) ∧
      D (rotor m (along A z) x) = rotor m (A.T 2) (D x) := by
  obtain ⟨D,hd⟩ := carry_axis h hb hv hz
  refine ⟨D,fun x hx => ⟨(hd _ hx).1,(hd _ hx).2,?_⟩⟩
  have hp (n : ℕ) : (along A z ^ n) x ∈ V ∧
      D ((along A z ^ n) x) = (A.T 2 ^ n) (D x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact ⟨along_mem hv z _ ih.1, ((hd _ ih.1).2).trans (congrArg (A.T 2) ih.2)⟩
  have he (n : ℕ) := (hp n).2
  have he' := (hd x hx).2
  interval_cases m <;> simp only [rotor,one_apply_eq_self,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,he,he']

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
