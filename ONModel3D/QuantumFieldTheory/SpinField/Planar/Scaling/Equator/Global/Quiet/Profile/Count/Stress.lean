module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Price
import Mathlib.Tactic.Ring

/-! Add the primitive on the diagonal of the physical lattice stress.
Its trace and divergence are exact. The size of each entry is controlled
in the units of a smaller test wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open Critical NonGaussian Real Stress.Fixed
open Selection.Speed (spacing)
open Selection.Observation.Estimate
open Discrete (Raw tensor vector)
open Rigid.Special.WallFilter (grad grad_add grad_smul grad_zero)
open Primitive (defect)

def corrected (a : Spacing) (U : Raw) (A : Observable) : Table :=
  fun i j => tensor a U i j + if i = j then (1/3:ℝ) • A else 0

theorem corrected_trace (a : Spacing) {U : Raw} (h : ∀ σ, (U σ).trace = 0)
    (A : Observable) : ∑ i, corrected a U A i i = A := by
  funext σ
  have he : ∑ i, U σ i i = 0 := h σ
  simp only [corrected,tensor,ite_true,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem tensor_divergence (a : Spacing) (U : Raw) :
    divergence a.val⁻¹ (tensor a U) = vector a U := by
  funext j
  rw [divergence,vector,Construction.Displacement.divergence,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor,grad_smul,Pi.smul_apply,grad,smul_smul,← pow_succ]

theorem corrected_divergence (a : Spacing) (U : Raw) (A : Observable) :
    divergence a.val⁻¹ (corrected a U A) = defect a.val⁻¹ (vector a U) A := by
  funext j
  rw [defect,← tensor_divergence a U,Pi.add_apply,Pi.smul_apply]
  simp only [divergence,corrected,grad_add,Pi.add_apply,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,grad_smul,Pi.smul_apply]
  intro i _ hi
  rw [ite_eq_right hi,grad_zero]
  rfl

variable {U : Raw} {u t P K : ℝ} {A : Observable}

theorem corrected_flux {m : ℕ} {f : Site → ℝ} (hf : ∀ z ∉ box m, f z = 0)
    (ht : ∀ σ, (U σ).trace = 0) (t : ℝ) (A : Observable) :
    traction (spacing t) m f (dilation (exp t)) (corrected (spacing t) U A) =
      flux m f (dilation (exp t)) (defect (exp t) (vector (spacing t) U) A) A := by
  have he : (spacing t).val⁻¹ = exp t := by simp [spacing,exp_neg]
  have h := dilation_flux (spacing t) hf (corrected (spacing t) U A)
  rw [corrected_trace _ ht,corrected_divergence,he] at h
  exact h

theorem tensor_budget (hu : 0 < u) (ht : Ward.price₃ U (log (u/64)+t) ≤ K)
    (i j : Fin 3) :
    u^3 * prediction (tensor (spacing t) U i j) (inner (exp t) u) ≤ 64^3*K := by
  let s := log (u/64)+t
  let b (i j) := prediction (tensor (spacing s) U i j) (Peak.Wall.terminal s)
  have hn (i j) : 0 ≤ b i j := prediction_nonneg ..
  have hb : b i j ≤ K := (Finset.single_le_sum (f := b i)
    (fun k _ => hn i k) (Finset.mem_univ j)).trans ((Finset.single_le_sum
      (f := fun i => ∑ j, b i j) (fun k _ => Finset.sum_nonneg fun l _ => hn k l)
      (Finset.mem_univ i)).trans ht)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by norm_num))
  have h₀ : 0 < u/64 := by positivity
  have he : exp s = u/64 * exp t := by unfold s; rw [exp_add,exp_log h₀]
  simp only [b,inner,Peak.Wall.terminal,tensor,spacing,exp_neg,inv_inv,prediction_smul,
    abs_of_pos (pow_pos (exp_pos _) 3),he,abs_of_pos (pow_pos (mul_pos h₀ (exp_pos t)) 3)]
  ring

theorem corrected_budget (hu : 0 < u) (ht : Ward.price₃ U (log (u/64)+t) ≤ K)
    (hU : ∀ i j, IsBoundedObservable (fun σ => U σ i j)) (hA : IsBoundedObservable A)
    (ha : u^3 * prediction A (inner (exp t) u) ≤ P) (i j : Fin 3) :
    u^3 * prediction (corrected (spacing t) U A i j) (inner (exp t) u) ≤ 64^3*K + P := by
  have h₁ := tensor_budget hu ht i j
  have hh := pow_nonneg hu.le 3
  have h₂ := prediction_nonneg A (inner (exp t) u)
  rw [corrected]
  by_cases h : i = j
  · rw [ite_eq_left h]
    have hx : IsBoundedObservable (tensor (spacing t) U i j) := (hU i j).smul _
    refine (mul_le_mul_of_nonneg_left (prediction_add_le hx (hA.smul (1/3:ℝ)) _) hh).trans ?_
    rw [prediction_smul,mul_add]
    exact add_le_add h₁ ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left h₂ (by norm_num : |(1/3:ℝ)| ≤ 1)) hh).trans ha)
  rw [ite_eq_right h,add_zero]
  exact h₁.trans (le_add_of_nonneg_right ((mul_nonneg hh h₂).trans ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
