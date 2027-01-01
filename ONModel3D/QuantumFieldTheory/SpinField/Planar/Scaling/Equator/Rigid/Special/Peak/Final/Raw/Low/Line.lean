module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Model
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Affine parameter lines describe simultaneous translation of a
patch and variation of curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

def base (t u a ℓ : ℝ) (x y : Point 2) : Parameters :=
  ((t,u),a,ℓ⁻¹ • x,ℓ⁻¹ • y)

def line (A ℓ : ℝ) : Directions →L[ℝ] Parameters :=
  (0 : Directions →L[ℝ] (ℝ × ℝ)).prod
    (((1/10000:ℝ) • ContinuousLinearMap.snd ℝ (Point 2) ℝ).prod
      (((ℓ⁻¹*A) • ContinuousLinearMap.fst ℝ (Point 2) ℝ).prod 0))

theorem line_apply (A ℓ : ℝ) (v : Directions) :
    line A ℓ v = ((0,0),v.2/10000,ℓ⁻¹ • A • v.1,0) := by
  simp [line,smul_smul,div_eq_mul_inv,mul_comm]
  rfl

theorem line_small (ha : A ∈ Icc (0:ℝ) 1) (hl : 1 ≤ ℓ)
    {v : Directions} (hv : ‖v‖ ≤ 1) : ‖line A ℓ v‖ ≤ 1 := by
  have hp := zero_lt_one.trans_le hl
  have hh : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1 := max_le_iff.mp hv
  rw [line_apply]
  simp only [Prod.norm_def,max_le_iff,norm_zero,zero_le_one,true_and,and_true,norm_div,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,Real.norm_of_nonneg ha.1]
  refine ⟨?_,?_⟩
  · norm_num
    have ht := hh.2
    rw [Real.norm_eq_abs] at ht
    linarith only [ht]
  exact (mul_le_of_le_one_left (mul_nonneg ha.1 (norm_nonneg _))
    (inv_le_one_of_one_le₀ hl)).trans ((mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hh.1)

def family (t u a ℓ A : ℝ) (x : Point 2) (v : Directions) (y : Point 2) :=
  value (base t u a ℓ x y + line A ℓ v)

theorem family_smooth (t u a ℓ A : ℝ) (x : Point 2) :
    ContDiff ℝ ∞ (Function.uncurry (family t u a ℓ A x)) := by
  have hb : ContDiff ℝ ∞ (fun p : Directions × Point 2 => base t u a ℓ x p.2) := by
    unfold base
    fun_prop
  have hh := regular.comp (hb.add ((line A ℓ).contDiff.comp contDiff_fst))
  exact hh

theorem location (t u a ℓ A : ℝ) (x y : Point 2) (v : Directions) :
    base t u a ℓ x y + line A ℓ v =
      base t u (a+v.2/10000) ℓ (x+A • v.1) y := by
  rw [line_apply]
  simp [base,smul_add]

theorem physical (hℓ : 0 < ℓ) (hs : 0 < s) (t u A : ℝ) (x y v : Point 2) :
    family t u (s*ℓ^2) ℓ A x (v,0) y = lengthLog t s (x+A • v) u y := by
  rw [family,location]
  simp only [zero_div,add_zero]
  rw [exact_value _ (by change 0 ≤ s*ℓ^2; positivity)]
  exact rescale hℓ _ _ _ _ _

theorem move (t u a ℓ A : ℝ) (x y : Point 2) (v : Directions) (p : ℝ) :
    family t u (a+p/10000) ℓ A x v y = family t u a ℓ A x ((0,p)+v) y := by
  rw [family,family,location,location]
  simp only [Prod.snd_add,Prod.fst_add,zero_add,add_div,add_assoc]

theorem distance (hℓ : 0 < ℓ) (t u a ℓ' : ℝ) (x y z : Point 2) (v : Directions) :
    dist (base t u a ℓ x y + line ℓ' ℓ v) (base t u a ℓ x z + line ℓ' ℓ v) =
      dist y z/ℓ := by
  rw [dist_add_right]
  simp only [base,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hℓ).le,inv_mul_eq_div]

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
