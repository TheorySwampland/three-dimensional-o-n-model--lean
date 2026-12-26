module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Action

/-! Each central rotation is a product of two real-linear reflections. Both reflections preserve product volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {E : Type}

theorem norm_pair (θ : ℝ) (x y : ℂ) :
    ‖(cos θ : ℂ) * x - (sin θ : ℂ) * y‖ ^ 2 +
      ‖(sin θ : ℂ) * x + (cos θ : ℂ) * y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * sin_sq_add_cos_sq θ

theorem centers_sq (θ : ℝ) (C : Center E → ℂ) (e : E) :
    ‖centers θ C (e,true)‖ ^ 2 + ‖centers θ C (e,false)‖ ^ 2 =
      ‖C (e,true)‖ ^ 2 + ‖C (e,false)‖ ^ 2 :=
  norm_pair θ (C (e,true)) (C (e,false))

def mirror (θ : ℝ) : (Center E → ℂ) →ₗ[ℝ] (Center E → ℂ) where
  toFun C l :=
    if l.2 then
      (cos θ : ℂ) * C (l.1,true) + (sin θ : ℂ) * C (l.1,false)
    else
      (sin θ : ℂ) * C (l.1,true) - (cos θ : ℂ) * C (l.1,false)
  map_add' C D := by
    funext ⟨e,p⟩
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply] <;> ring
  map_smul' t C := by
    funext ⟨e,p⟩
    cases p <;> simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul,
      Bool.false_eq_true, ↓reduceIte] <;> ring

theorem mirror_mirror (θ : ℝ) (C : Center E → ℂ) :
    mirror θ (mirror θ C) = C := by
  have h : (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast sin_sq_add_cos_sq θ
  funext ⟨e,p⟩
  cases p <;> simp only [mirror, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte]
  · linear_combination C (e,false) * h
  · linear_combination C (e,true) * h

theorem centers_eq (θ : ℝ) : centers (E := E) θ = (mirror θ) ∘ (mirror 0) := by
  funext C ⟨e,p⟩
  cases p <;> simp [centers, mirror, sub_eq_add_neg]

variable [Fintype E]

theorem mirror_preserving (θ : ℝ) : MeasurePreserving (mirror (E := E) θ) := by
  have h : (LinearMap.det (mirror (E := E) θ)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp,
      show (mirror (E := E) θ).comp (mirror θ) = LinearMap.id from
        LinearMap.ext (mirror_mirror θ), LinearMap.det_id]
  have hd : LinearMap.det (mirror (E := E) θ) ≠ 0 := fun h₀ => by
    rw [h₀, zero_pow (by decide : 2 ≠ 0)] at h
    exact zero_ne_one h
  refine ⟨(mirror θ).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd]
  rcases sq_eq_one_iff.mp h with h | h <;> simp [h]

theorem centers_preserving (θ : ℝ) : MeasurePreserving (centers (E := E) θ) := by
  rw [centers_eq]
  exact (mirror_preserving θ).comp (mirror_preserving 0)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
