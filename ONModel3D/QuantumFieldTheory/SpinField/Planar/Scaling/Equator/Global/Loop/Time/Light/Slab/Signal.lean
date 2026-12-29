module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Reality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Independent signed displacements through finite configuration sums -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency

variable (odd : Bool) (m : ℕ)

def signedMap : (ℤ → ℂ) →ₗ[ℂ] ℂ where
  toFun := signed odd m
  map_add' f g := by
    simp only [signed,Pi.add_apply,mul_add,add_sub_add_comm,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,signed,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def sampleMap (n : ℕ) : ((Fin n → ℤ) → ℂ) →ₗ[ℂ] ℂ where
  toFun := sample odd m n
  map_add' f g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sample,sample,sample]
      refine Eq.trans ?_ (map_add (signedMap odd m)
        (fun j => sample odd m n fun a => f (Fin.cons j a))
        (fun j => sample odd m n fun a => g (Fin.cons j a)))
      apply congrArg (signed odd m)
      exact funext fun j => ih (fun a => f (Fin.cons j a)) (fun a => g (Fin.cons j a))
  map_smul' c f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sample,sample,RingHom.id_apply]
      refine Eq.trans ?_ (map_smul (signedMap odd m) c
        (fun j => sample odd m n fun a => f (Fin.cons j a)))
      apply congrArg (signed odd m)
      exact funext fun j => ih (fun a => f (Fin.cons j a))

theorem signed_mul (f : ℤ → ℂ) (c : ℂ) :
    signed odd m (fun j => f j * c) = signed odd m f * c := by
  simp_rw [mul_comm _ c]
  exact map_smul (signedMap odd m) c f

theorem sample_prod (n : ℕ) (f : Fin n → ℤ → ℂ) :
    sample odd m n (fun a => ∏ i, f i (a i)) = ∏ i, signed odd m (f i) := by
  induction n with
  | zero => simp [sample]
  | succ n ih =>
    rw [sample,Fin.prod_univ_succ]
    apply Eq.trans _ (signed_mul odd m (f 0) (∏ i : Fin n, signed odd m (f i.succ)))
    apply congrArg (signed odd m)
    funext j
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    refine Eq.trans (map_smul (sampleMap odd m n) (f 0 j)
      (fun a : Fin n → ℤ => ∏ i : Fin n, f i.succ (a i))) ?_
    exact congrArg (fun z : ℂ => f 0 j * z) (ih fun i => f i.succ)

theorem signed_prod (n : ℕ) (f : Fin (n+1) → ℤ → ℂ) :
    sample odd m n (fun a => signed odd m (fun j => ∏ i, f i ((Fin.cons j a : Fin (n+1) → ℤ) i))) =
      ∏ i, signed odd m (f i) := by
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [signed_mul]
  refine Eq.trans (map_smul (sampleMap odd m n) (signed odd m (f 0))
    (fun a : Fin n → ℤ => ∏ i : Fin n, f i.succ (a i))) ?_
  exact congrArg (fun z : ℂ => signed odd m (f 0) * z)
    (sample_prod odd m n fun i => f i.succ)

private theorem linear_sum {ι T : Type*} [Fintype ι]
    (H : (T → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) (f : ι → T → ℂ) :
    H (fun a => ∑ x, w x * f x a) = ∑ x, w x * H (f x) := by
  have ht : (fun a => ∑ x, w x * f x a) = ∑ x, w x • f x := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [ht,map_sum]
  exact Finset.sum_congr rfl fun x _ => map_smul H _ _

theorem signed_sum {ι : Type*} [Fintype ι] (w : ι → ℂ) (f : ι → ℤ → ℂ) :
    signed odd m (fun a => ∑ x, w x * f x a) = ∑ x, w x * signed odd m (f x) :=
  linear_sum (signedMap odd m) w f

/-- The innermost signed experiment may be placed at any one
distinguished slot, with a separate sum of the other offsets. -/
theorem sampled_sum {ι : Type*} [Fintype ι] (n : ℕ) (w : ι → ℂ)
    (f : ι → Fin (n+1) → ℤ → ℂ) :
    sample odd m n (fun a => signed odd m
      (fun j => ∑ x, w x * ∏ i, f x i ((Fin.cons j a : Fin (n+1) → ℤ) i))) =
      ∑ x, w x * ∏ i, signed odd m (f x i) := by
  have he (a : Fin n → ℤ) := signed_sum odd m w
    (fun x j => ∏ i, f x i ((Fin.cons j a : Fin (n+1) → ℤ) i))
  simp_rw [he]
  refine Eq.trans (linear_sum (sampleMap odd m n) w
    (fun x a => signed odd m (fun j => ∏ i, f x i ((Fin.cons j a : Fin (n+1) → ℤ) i)))) ?_
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun z : ℂ => w x * z) (signed_prod odd m n (f x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
