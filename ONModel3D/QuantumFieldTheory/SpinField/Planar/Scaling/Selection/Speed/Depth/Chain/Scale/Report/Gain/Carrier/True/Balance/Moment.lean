module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Fibre
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moment bounds on finite records and their posterior means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}

variable {N : ℝ}

/-- The bound is on the root of the moment. -/
structure Moment (p : Law X) (k : ℕ) (M : ℝ) (f : X → ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : p.mean (fun x => |f x|^k) ≤ M^k

theorem Moment.mono (h : Moment p k M f) (e : M ≤ N) : Moment p k N f :=
  ⟨h.nonneg.trans e,h.bound.trans (pow_le_pow_left₀ h.nonneg e k)⟩

theorem Moment.dom (h : Moment p k M f) (e : ∀ x, |g x| ≤ |f x|) : Moment p k M g :=
  ⟨h.nonneg,(p.mean_mono fun x => pow_le_pow_left₀ (abs_nonneg _) (e x) k).trans h.bound⟩

theorem Moment.uniform (p : Law X) (k : ℕ) (hM : 0 ≤ M) (e : ∀ x, |f x| ≤ M) :
    Moment p k M f :=
  ⟨hM,p.mean_le fun x => pow_le_pow_left₀ (abs_nonneg _) (e x) k⟩

theorem Moment.post (h : Moment p k M f) (hk : 0 < k) (u : X → I) :
    Moment p k M (expect p u f) := by
  refine ⟨h.nonneg,(p.mean_mono (expect_power p u f hk)).trans ?_⟩
  rw [expect_mean]
  exact h.bound

theorem Moment.sq (h : Moment p (2*k) M f) : Moment p k (M^2) (fun x => f x^2) := by
  refine ⟨sq_nonneg _,?_⟩
  simpa only [pow_mul,abs_pow] using h.bound

theorem Moment.mul (h : Moment p k M f) (hN : 0 ≤ N) (e : ∀ x, |g x| ≤ N) :
    Moment p k (N*M) (fun x => g x * f x) := by
  refine ⟨mul_nonneg hN h.nonneg,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.bound (pow_nonneg hN _))
  rw [← p.mean_const_mul]
  refine p.mean_mono fun x => ?_
  rw [abs_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (e x) k)
    (pow_nonneg (abs_nonneg _) _)

theorem Moment.add (h : Moment p k M f) (h' : Moment p k N g) (hk : 0 < k) :
    Moment p k (2*(M+N)) (fun x => f x + g x) := by
  have hm := h.nonneg
  have hn := h'.nonneg
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ p.mean (fun x => 2^(k-1) * (|f x|^k + |g x|^k)) := p.mean_mono fun x =>
      (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
    _ ≤ 2^(k-1) * ((M+N)^k + (M+N)^k) := by
      rw [p.mean_const_mul,p.mean_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (h.mono (le_add_of_nonneg_right hn)).bound
        (h'.mono (le_add_of_nonneg_left hm)).bound) (by positivity)
    _ = _ := by
      rw [← two_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel hk,mul_pow]

theorem Moment.sub (h : Moment p k M f) (h' : Moment p k N g) (hk : 0 < k) :
    Moment p k (2*(M+N)) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add (h'.dom (g := fun x => -g x)
    fun x => le_of_eq (abs_neg _)) hk

theorem Moment.sum (s : Finset I) {F : I → X → ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, Moment p k M (F i)) :
    Moment p k (s.card*M) (fun x => ∑ i ∈ s, F i x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ p.mean (fun x => (s.card:ℝ)^k * ∑ i ∈ s, |F i x|^(k+1)) := p.mean_mono fun x =>
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) (k+1)).trans
        (pow_sum_le_card_mul_sum_pow (fun i _ => abs_nonneg (F i x)) k)
    _ ≤ (s.card:ℝ)^k * ∑ _i ∈ s, M^(k+1) := by
      rw [p.mean_const_mul,p.mean_sum s (fun i x => |F i x|^(k+1))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (h i hi).bound) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,← pow_succ,mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
