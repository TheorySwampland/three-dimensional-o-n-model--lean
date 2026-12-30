module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Causal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A bounded forward wave with expanding multiplier vanishes, including over a truncated stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open MvPowerSeries IsLocalRing
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (maximal_series read read_tail)

section

variable {R : Type} [CommRing R] [Algebra ℝ R] {x y : ℕ → R}

theorem bound_sub (hx : WeakBound x) (hy : WeakBound y) : WeakBound (x-y) := by
  intro μ
  obtain ⟨A,hA⟩ := hx μ
  obtain ⟨B,hB⟩ := hy μ
  refine ⟨A+B,fun n => ?_⟩
  rw [Pi.sub_apply,map_sub]
  exact (abs_sub _ _).trans (add_le_add (hA n) (hB n))

theorem bound_mul (a : R) (hx : WeakBound x) : WeakBound (fun n => a * x n) :=
  fun μ => hx (μ.comp (LinearMap.mul ℝ R a))

theorem bound_difference (a : R) (hx : WeakBound x) :
    WeakBound (fun n => x (n+1) - a * x n) := by
  have hs : WeakBound (fun n => x (n+1)) := by
    intro μ
    obtain ⟨A,hA⟩ := hx μ
    exact ⟨A,fun n => hA (n+1)⟩
  exact bound_sub hs (bound_mul a hx)

private theorem real_zero {a : ℝ} (ha : 1 < a) (f : ℕ → ℝ) {C : ℝ} (hf : ∀ n, |f n| ≤ C)
    (he : ∀ n, f (n+1) = a * f n) (n : ℕ) : f n = 0 := by
  by_contra h
  have hp := abs_pos.mpr h
  have hi (k : ℕ) : f (n+k) = a^k * f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc,he,ih,pow_succ',mul_assoc]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C / |f n|) ha
  have ht := hf (n+k)
  rw [hi,abs_mul,abs_of_pos (pow_pos (one_pos.trans ha) _)] at ht
  exact (not_lt_of_ge ht) ((div_lt_iff₀ hp).mp hk)

private theorem bounded_zero {a : R} {b : ℝ} (hb : 1 < b) (hx : WeakBound x)
    (he : ∀ n, x (n+1) = a * x n) (m : ℕ)
    (hp : ∀ n, (a - b • (1 : R))^m * x n = 0) : ∀ n, x n = 0 := by
  induction m generalizing x with
  | zero => simpa only [pow_zero,one_mul] using hp
  | succ m ih =>
    let d := a - b • (1 : R)
    have hd : ∀ n, d * x n = 0 := ih (bound_mul d hx)
      (fun n => by rw [he,mul_left_comm])
      (fun n => by rw [← mul_assoc,← pow_succ]; exact hp n)
    intro n
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro μ
    obtain ⟨C,hC⟩ := hx μ
    refine real_zero hb _ hC (fun i => ?_) n
    have h := hd i
    dsimp only [d] at h
    rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at h
    rw [he,h,map_smul,smul_eq_mul]

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

theorem sample_nilpotent (a : (ι → ℝ) → ℝ) :
    (sample F M a - a 0 • (1 : Separated.Quotient F M))^(M+1) = 0 := by
  rw [← sample_const F M (a 0)]
  let p := formal a - formal (fun _ : ι → ℝ => a 0)
  have hp : p ∈ maximalIdeal (MvPowerSeries ι ℝ) := by
    rw [maximal_series]
    rw [show p = formal a - formal (fun _ : ι → ℝ => a 0) from rfl,map_sub,constant,constant,sub_self]
  have ht : read F M (p^(M+1)) = 0 := read_tail F M (Ideal.pow_mem_pow hp _)
  have he := congrArg (Separated.project F M) ht
  simpa only [sample,p,map_pow,map_sub,map_zero] using he

theorem decay_unique (a : (ι → ℝ) → ℝ) (ha : 1 < a 0)
    {x : ℕ → Separated.Quotient F M} (hx : WeakBound x)
    (he : ∀ n, x (n+1) = sample F M a * x n) : ∀ n, x n = 0 :=
  bounded_zero (R := Separated.Quotient F M) (a := sample F M a) (x := x) ha hx he (M+1)
    (fun n => by rw [sample_nilpotent]; exact zero_mul (x n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
