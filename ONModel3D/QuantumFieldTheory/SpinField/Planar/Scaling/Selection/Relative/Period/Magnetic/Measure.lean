module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Base
import Mathlib.Tactic.Ring

/-! Weighted transport of local diagram functionals, defined by
pullback of bounded Borel tests. No measurability of a moving
Dirac mass in the norm topology is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N

open Filter MeasureTheory Network
open scoped Topology

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

variable (f : Ω → Λ) (w : Ω → ℝ) (hf : Measurable f) (hw : Measurable w)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, |w x| ≤ K)

def image (u : Table.Map Λ) : Table.Map Ω :=
  Table.ofBound (fun x => w x * u (f x)) (hw.mul ((Table.measurable u).comp hf)) (K * ‖u‖)
    fun x => by
      rw [norm_mul]
      exact mul_le_mul (show ‖w x‖ ≤ K from h x) (Table.norm_eval_le u _) (norm_nonneg _) hK

theorem image_bound (u : Table.Map Λ) : ‖image f w hf hw hK h u‖ ≤ K * ‖u‖ := by
  apply (Table.norm_le (mul_nonneg hK (norm_nonneg u))).mpr
  intro x
  change ‖w x * u (f x)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (show ‖w x‖ ≤ K from h x) (Table.norm_eval_le u _) (norm_nonneg _) hK

def pull : Table.Map Λ →L[ℝ] Table.Map Ω :=
  LinearMap.mkContinuous
    { toFun := image f w hf hw hK h
      map_add' := fun u v => Table.ext fun x => mul_add _ (u (f x)) (v (f x))
      map_smul' := fun c u => Table.ext fun x => mul_left_comm (w x) c (u (f x)) }
    K (image_bound f w hf hw hK h)

@[simp] theorem pull_apply (u : Table.Map Λ) (x : Ω) :
    pull f w hf hw hK h u x = w x * u (f x) := rfl

theorem norm_pull_le : ‖pull f w hf hw hK h‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK (image_bound f w hf hw hK h)

variable (P : Table.Map Λ →L[ℝ] Table.Map Ω)
    (hP : ∀ μ : N Ω, (eval Ω μ).comp P ∈ normal Λ)

def transfer : N Ω →L[ℝ] N Λ :=
  (((ContinuousLinearMap.compL ℝ (Table.Map Λ) (Table.Map Ω) ℝ).flip P).comp
    (eval Ω)).codRestrict (normal Λ) hP

theorem norm_transfer_le : ‖transfer P hP‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro μ
  exact ((eval Ω μ).opNorm_comp_le P).trans_eq (mul_comm _ _)

@[simp] theorem eval_transfer (μ : N Ω) (u : Table.Map Λ) :
    eval Λ (transfer P hP μ) u = eval Ω μ (P u) := rfl

theorem normal_image (μ : N Ω) : (eval Ω μ).comp (pull f w hf hw hK h) ∈ normal Λ := by
  intro u C hC hu ht
  apply μ.property _ (K*C) (mul_nonneg hK hC)
  · exact fun n => (pull f w hf hw hK h).le_of_opNorm_le_of_le
      (norm_pull_le f w hf hw hK h) (hu n)
  intro x
  simpa only [mul_zero] using! (ht (f x)).const_mul (w x)

def push : N Ω →L[ℝ] N Λ :=
  transfer _ (normal_image f w hf hw hK h)

theorem norm_push_le : ‖push f w hf hw hK h‖ ≤ K :=
  (norm_transfer_le _ _).trans (norm_pull_le f w hf hw hK h)

@[simp] theorem eval_push (μ : N Ω) (u : Table.Map Λ) :
    eval Λ (push f w hf hw hK h μ) u = eval Ω μ (pull f w hf hw hK h u) := rfl

theorem push_dirac (x : Ω) : push f w hf hw hK h (dirac x) = w x • dirac (f x) := by
  apply N.ext
  intro u
  rw [eval_push,eval_dirac,pull_apply,map_smul,_root_.smul_apply,eval_dirac]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.N
end
