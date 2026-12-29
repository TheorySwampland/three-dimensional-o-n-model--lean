module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cross
import Mathlib.Data.Fin.Tuple.Basic

/-! # The independent signed sums in a reflected eight-point array -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency

/-- Independent sums over the time offsets of the reflected copies. -/
def sample (odd : Bool) (m : ℕ) : (n : ℕ) → ((Fin n → ℤ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | n+1, f => signed odd m fun j => sample odd m n (fun a => f (Fin.cons j a))

def Inside {n : ℕ} (m : ℕ) (a : Fin n → ℤ) : Prop :=
  ∀ i, (a i).natAbs ≤ 100*m

theorem sample_le (odd : Bool) (m n : ℕ) (f : (Fin n → ℤ) → ℂ) {B : ℝ}
    (h : ∀ a, Inside m a → ‖f a‖ ≤ B) : ‖sample odd m n f‖ ≤ weight m ^ n * B := by
  induction n with
  | zero =>
    rw [sample, pow_zero, one_mul]
    exact h _ fun i => Fin.elim0 i
  | succ n ih =>
    rw [sample, pow_succ', mul_assoc]
    refine signed_le odd m _ fun j hj => ih _ fun a ha => h _ ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hj
    | succ i => simpa only [Fin.cons_succ] using ha i

/-- One ordinary analytic gap and two separately tilted gaps suffice for
the whole eightfold array. Only the innermost time sum needs cancellation. -/
theorem array_le (odd : Bool) (m : ℕ) (F : (Fin 7 → ℤ) → ℤ → ℤ → ℤ → ℂ)
    {B q : ℝ} (hB : 0 ≤ B) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (hx : ∀ a, Inside m a → ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) B q (fun k => F a k 0 j))
    (hy : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun l => F a k l j))
    (ht : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m → Samples (100*m) B q (F a k l)) :
    ‖sample odd m 7 (fun a => signed odd m (F a 0 0))‖ ≤
      weight m ^ 7 * (3^(2*m+2) * (3^(2*m+2) * (weight m * (2*B*q^(m+1))))) :=
  sample_le odd m 7 _ fun a ha =>
    double_cross odd (F a) hB hq₀ hq (hx a ha) (hy a ha) (ht a ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
