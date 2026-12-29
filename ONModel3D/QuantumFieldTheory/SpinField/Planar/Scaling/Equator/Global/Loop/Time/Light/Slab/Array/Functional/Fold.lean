module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity

/-! # Independent linear filters in a finite array -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

/-- Apply one linear filter to each integer coordinate of an array. -/
def functionalSampleMap : {d : ℕ} → (Fin d → (ℤ → ℂ) →ₗ[ℂ] ℂ) →
    ((Fin d → ℤ) → ℂ) →ₗ[ℂ] ℂ
  | 0, _ =>
    { toFun := fun f => f Fin.elim0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | d+1, P =>
    { toFun := fun f => P 0 (fun j => functionalSampleMap (fun i : Fin d => P i.succ)
        (fun a => f (Fin.cons j a)))
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
        funext j
        exact map_add (functionalSampleMap (fun i : Fin d => P i.succ))
          (fun a => f (Fin.cons j a)) (fun a => g (Fin.cons j a))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        funext j
        exact map_smul (functionalSampleMap (fun i : Fin d => P i.succ)) c
          (fun a => f (Fin.cons j a)) }

theorem functionalSampleMap_succ {d : ℕ} (P : Fin (d+1) → (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (f : (Fin (d+1) → ℤ) → ℂ) :
    functionalSampleMap P f = P 0 (fun j => functionalSampleMap (fun i : Fin d => P i.succ)
      (fun a => f (Fin.cons j a))) := rfl

namespace Cancellation

/-- An array bounded on the rectangular support remains bounded after all
independent filters, with one coefficient bound per axis. -/
theorem sample_bound {d m : ℕ} (P : Fin d → (ℤ → ℂ) →ₗ[ℂ] ℂ) (H : Fin d → ℕ)
    (hc : ∀ i, Cancellation m (H i) (P i)) (f : (Fin d → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a, Inside m a → ‖f a‖ ≤ B) :
    ‖functionalSampleMap P f‖ ≤ (Real.exp (310*m))^d * B := by
  induction d with
  | zero =>
    simpa only [functionalSampleMap, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_mul]
      using hf Fin.elim0 (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [functionalSampleMap_succ, pow_succ', mul_assoc]
    refine (hc 0).bound _ _ (by positivity) fun j hj =>
      ih (fun i => P i.succ) (fun i => H i.succ) (fun i => hc i.succ)
        _ (fun a ha => hf _ ?_)
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hj
    | succ i => simpa only [Fin.cons_succ] using ha i

end Cancellation

private theorem linear_mul (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (f : ℤ → ℂ) (c : ℂ) :
    p (fun j => f j * c) = p f * c := by
  simp_rw [mul_comm _ c]
  exact map_smul p c f

theorem functional_prod {d : ℕ} (P : Fin d → (ℤ → ℂ) →ₗ[ℂ] ℂ) (f : Fin d → ℤ → ℂ) :
    functionalSampleMap P (fun a => ∏ i, f i (a i)) = ∏ i, P i (f i) := by
  induction d with
  | zero =>
    simp [functionalSampleMap]
  | succ d ih =>
    rw [functionalSampleMap_succ, Fin.prod_univ_succ]
    apply Eq.trans _ (linear_mul (P 0) (f 0) (∏ i : Fin d, P i.succ (f i.succ)))
    apply congrArg (P 0)
    funext j
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine Eq.trans (map_smul (functionalSampleMap (fun i : Fin d => P i.succ)) (f 0 j)
      (fun a : Fin d → ℤ => ∏ i : Fin d, f i.succ (a i))) ?_
    exact congrArg (fun z : ℂ => f 0 j * z) (ih (fun i => P i.succ) fun i => f i.succ)

theorem functional_sampled_prod {d : ℕ}
    (P : Fin (d+1) → (ℤ → ℂ) →ₗ[ℂ] ℂ) (f : Fin (d+1) → ℤ → ℂ) :
    functionalSampleMap (fun i : Fin d => P i.succ) (fun a => P 0
      (fun j => ∏ i, f i ((Fin.cons j a : Fin (d+1) → ℤ) i))) = ∏ i, P i (f i) := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [linear_mul]
  refine Eq.trans (map_smul (functionalSampleMap (fun i : Fin d => P i.succ)) (P 0 (f 0))
    (fun a : Fin d → ℤ => ∏ i : Fin d, f i.succ (a i))) ?_
  exact congrArg (fun z : ℂ => P 0 (f 0) * z)
    (functional_prod (fun i : Fin d => P i.succ) fun i => f i.succ)

private theorem linear_sum {ι T : Type*} [Fintype ι]
    (A : (T → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) (f : ι → T → ℂ) :
    A (fun a => ∑ x, w x * f x a) = ∑ x, w x * A (f x) := by
  have h : (fun a => ∑ x, w x * f x a) = ∑ x, w x • f x := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun x _ => map_smul A _ _

/-- Independent filters may be applied to each factor before summing over
the common finite configuration. -/
theorem functional_sampled_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (P : Fin (d+1) → (ℤ → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) (f : ι → Fin (d+1) → ℤ → ℂ) :
    functionalSampleMap (fun i : Fin d => P i.succ) (fun a => P 0
      (fun j => ∑ x, w x * ∏ i, f x i ((Fin.cons j a : Fin (d+1) → ℤ) i))) =
      ∑ x, w x * ∏ i, P i (f x i) := by
  have he (a : Fin d → ℤ) := linear_sum (P 0) w
    (fun x j => ∏ i, f x i ((Fin.cons j a : Fin (d+1) → ℤ) i))
  simp_rw [he]
  refine Eq.trans (linear_sum (functionalSampleMap (fun i : Fin d => P i.succ)) w
    (fun x a => P 0 (fun j => ∏ i, f x i ((Fin.cons j a : Fin (d+1) → ℤ) i)))) ?_
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (fun z : ℂ => w x * z) (functional_sampled_prod P (f x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
