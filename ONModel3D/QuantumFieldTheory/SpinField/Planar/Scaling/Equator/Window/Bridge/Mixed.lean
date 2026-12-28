module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Compare

/-! The two real spin directions may differ. The absolute
values of the directional weights in the walk are unchanged. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Prediction.Wick NonGaussian.Bridge.Prediction.Clone
open scoped ComplexConjugate

variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]

def product (f : Terms I) (a b : I) (u v : ℂ) :=
  (conj u * v * f (single a) (single b)).re + (u * v * f 0 (single b + single a)).re

def contrast (f : Terms I) (a b : I) (u v : ℂ) :=
  zero f * product f a b u v - 2 * one f a u * one f b v

omit [Fintype I] in
theorem contrast_neg (f : Terms I) (a b : I) (u v : ℂ) :
    contrast f a b (-u) v = -contrast f a b u v := by
  simp only [contrast, product, one, map_neg, neg_mul, Complex.neg_re]
  ring

section

variable (π : L → I) {m : ℕ} (J : I → I → ℝ) (h : I → ℂ)

theorem clone_product (hm : 0 < m) (S : Finset L) (a b : I) (u v : ℂ) :
    mixed S (direction π m a u) (direction π m b v) (table π m J h) =
      normal m (count π S) * product (sum J h (seed m (count π S))) a b u v := by
  simp only [mixed,value,front_dir,back_dir,smul_apply,unmarked π J h hm,
    probe_back π J h hm,probe_front π J h hm,zero_add,map_smul,Pi.smul_apply,smul_eq_mul,
    read π J h hm,product,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem clone_covariance (hm : 0 < m) (S : Finset L) (a b : I) (u v : ℂ) :
    covariance S (direction π m a u) (direction π m b v) (table π m J h) =
      normal m (count π S)^2 * contrast (sum J h (seed m (count π S))) a b u v := by
  rw [covariance,value_eq π J h hm,clone_product π J h hm,slope_eq π J h hm,slope_eq π J h hm,
    contrast]
  ring

theorem charge_eq (hm : 0 < m) (a b : I) (S : Finset L) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    charge (fun x y => rates m J (π x) (π y)) (direction π m a u) (direction π m b v)
      S (table π m J h) = normal m (count π S) * response π m J h b S a := by
  have he : modulus (direction π m b v) = modulus (direction π m b u) := by
    funext x
    simp only [modulus, direction, norm_mul, hu, hv]
  rw [← path_charge π J h hm a b S u hu, charge, he, charge]

end

theorem mixed_bound {J : I → I → ℝ} {m : ℕ} {h : I → ℂ} {b : I} {U : (I → ℕ) → I → ℝ} (g : Majorant m J h b U)
    (hj : ∀ i j, 0 ≤ J i j) (hm : 0 < m) (hc : Factors (rates m J))
    (a : I) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hf : 0 < zero (sum J h (seed m fun _ => m))) :
    contrast (sum J h (seed m fun _ => m)) a b u v ≤
      zero (sum J h (seed m fun _ => m)) * U (fun _ => m) a := by
  let τ := (Prod.fst : I × Fin m → I)
  let T := (Finset.univ : Finset (I × Fin m))
  have he : count τ T = fun _ => m := funext (full_count m)
  have hp := normal_pos (I := I) hm (fun _ => m)
  have ht' : 0 < value T (table τ m J h) := by
    rw [value_eq τ J h hm,he]
    exact mul_pos hp hf
  have hh := gram_bound (hc.map τ) (lift τ m h) (direction τ m a u) (direction τ m b v) ht'
  change covariance T _ _ (table τ m J h) ≤ value T (table τ m J h) *
    charge _ _ _ T (table τ m J h) at hh
  rw [clone_covariance τ J h hm,value_eq τ J h hm,charge_eq τ J h hm a b T u v hu hv,he] at hh
  have hs : below m (count τ T) := by rw [he]; exact fun _ => le_rfl
  have ht := g.bound hj hm hs a
  rw [he] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le)
    (mul_pos hp hf).le).trans_eq ?_)
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
