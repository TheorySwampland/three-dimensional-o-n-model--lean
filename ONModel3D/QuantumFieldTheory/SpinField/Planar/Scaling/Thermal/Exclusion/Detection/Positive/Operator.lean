module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Kernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive local forms can be tested after averaging on both sides
by a symmetric nonnegative kernel of total mass one. The resulting
continuous kernel retains the original quadratic bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical


abbrev Test (I : Type) [Fintype I] := C(Config I, ℝ)

structure Smoother (I : Type) [Fintype I] extends Kernel I where
  symmetric : ∀ x y, value (x,y) = value (y,x)
  mass : ∀ x, (∫ y, value (x,y) ∂prior I) = 1

variable {I : Type} [Fintype I]

namespace Smoother

variable (S : Smoother I) (f : Test I)

def row : C(Config I,Test I) :=
  ContinuousMap.curry ⟨_,S.continuous⟩

theorem row_eq (x y : Config I) : S.row x y = S.value (x,y) := rfl

def smooth : Test I := ∫ x, f x • S.row x ∂prior I

theorem integrable_row : Integrable (fun x => f x • S.row x) (prior I) :=
  (f.continuous.smul S.row.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem smooth_apply (x : Config I) : S.smooth f x = S.act f x := by
  rw [smooth,ContinuousMap.integral_apply (S.integrable_row f),Kernel.act]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [ContinuousMap.smul_apply,row_eq,S.symmetric,smul_eq_mul,mul_comm]

theorem invariant : (∫ x, S.smooth f x ∂prior I) = ∫ x, f x ∂prior I := by
  simp_rw [smooth_apply,Kernel.act]
  rw [swap (f := fun x y => S.value (x,y) * f y) (S.continuous.mul
    (f.continuous.comp continuous_snd))]
  have h (x : Config I) : (∫ y, S.value (y,x) ∂prior I) = 1 := by
    simp_rw [fun y => S.symmetric y x]
    exact S.mass x
  simp_rw [integral_mul_const,h,one_mul]

theorem square (x : Config I) : S.smooth f x * S.smooth f x ≤ S.smooth (f*f) x := by
  let α := S.smooth f x
  let w (y : Config I) := S.value (x,y)
  have hw : Continuous w := S.continuous.comp (continuous_const.prodMk continuous_id)
  have h₁ : Integrable (fun y => w y * (f y * f y)) (prior I) :=
    (hw.mul (f.continuous.mul f.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun y => w y * f y) (prior I) :=
    (hw.mul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₃ : Integrable w (prior I) :=
    hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : (∫ y, w y * f y ∂prior I) = α := (S.smooth_apply f x).symm
  have h : 0 ≤ ∫ y, (w y * (f y * f y) - 2*α * (w y * f y) + α^2 * w y) ∂prior I := by
    apply integral_nonneg
    intro y
    exact (mul_nonneg (show 0 ≤ w y from S.positive _) (sq_nonneg (f y - α))).trans_eq
      (by ring)
  have hu : Integrable (fun y => w y * (f y * f y) - 2*α * (w y * f y)) (prior I) :=
    h₁.sub (h₂.const_mul _)
  rw [integral_add hu (h₃.const_mul (α^2)),
    integral_sub h₁ (h₂.const_mul (2*α)),integral_const_mul,integral_const_mul,ha,
    show (∫ y, w y ∂prior I) = 1 from S.mass x] at h
  rw [S.smooth_apply (f*f)]
  change α * α ≤ ∫ y, w y * (f y * f y) ∂prior I
  linarith only [h]

theorem contract :
    (∫ x, S.smooth f x * S.smooth f x ∂prior I) ≤ ∫ x, f x * f x ∂prior I := by
  refine le_trans (integral_mono
    (((S.smooth f).continuous.fun_mul (S.smooth f).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((S.smooth (f*f)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (S.square f)) ?_
  exact (S.invariant (f*f)).le

end Smoother

/-- The bilinear form pairs nonnegative spin functions nonnegatively. -/
structure Form (I : Type) [Fintype I] where
  pairing : Test I →L[ℝ] Test I →L[ℝ] ℝ
  positive : ∀ f g : Test I, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → 0 ≤ pairing f g

namespace Form

variable (B : Form I) (S : Smoother I)

def Controlled (M : ℝ) : Prop :=
  ∀ f : Test I, B.pairing f f ≤ M * ∫ x, f x * f x ∂prior I

def sandwich : Kernel I where
  value z := B.pairing (S.row z.1) (S.row z.2)
  continuous := (B.pairing.continuous.comp
    (S.row.continuous.comp continuous_fst)).clm_apply (S.row.continuous.comp continuous_snd)
  positive _ := B.positive _ _ (fun _ => S.positive _) (fun _ => S.positive _)

theorem action (g : Test I) (x : Config I) :
    (B.sandwich S).act g x = B.pairing (S.row x) (S.smooth g) := by
  rw [Smoother.smooth,Kernel.act, ← (B.pairing (S.row x)).integral_comp_comm (S.integrable_row g)]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl)

theorem pairing_eq (f g : Test I) :
    (∫ x, (B.sandwich S).act g x * f x ∂prior I) = B.pairing (S.smooth f) (S.smooth g) := by
  simp_rw [B.action S g]
  let T := B.pairing.flip (S.smooth g)
  change _ = T (∫ x, f x • S.row x ∂prior I)
  rw [← T.integral_comp_comm (S.integrable_row f)]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl)

theorem bound {M : ℝ} (hm : 0 ≤ M) (h : B.Controlled M) :
    (B.sandwich S).Bound M := by
  intro f hf
  let u : Test I := ⟨f, hf⟩
  exact (B.pairing_eq S u u).trans_le ((h _).trans
    (mul_le_mul_of_nonneg_left (S.contract u) hm))

end Form

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
