module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional covariance on finite records. The covariance with the
log likelihood gives the first order response of a posterior mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

variable {B d : ℝ}

def cov (p : Law X) (u : X → I) (f g : X → ℝ) (x : X) :=
  expect p u (fun y => f y * g y) x - expect p u f x * expect p u g x

theorem cov_comm (p : Law X) (u : X → I) (f g : X → ℝ) : cov p u f g = cov p u g f := by
  funext x
  rw [cov,cov,mul_comm (expect p u f x)]
  exact congrArg (· - _) (expect_congr p u x fun _ _ => mul_comm _ _)

theorem cov_center (p : Law X) (u : X → I) (f g : X → ℝ) :
    cov p u f g = expect p u (fun y => f y * (g y - expect p u g y)) := by
  funext x
  have he : expect p u (fun y => f y * expect p u g y) x =
      expect p u g x * expect p u f x := by
    refine Eq.trans ?_ (expect_mul p (sees_expect p u g) f x)
    exact expect_congr p u x fun y _ => mul_comm _ _
  simp only [cov,mul_sub,expect_sub,he,mul_comm (expect p u g x)]

theorem cov_known (p : Law X) (h : Sees u g) (f : X → ℝ) : cov p u f g = 0 := by
  rw [cov_center]
  funext x
  simp only [expect_known p h,sub_self,mul_zero,expect_const,Pi.zero_apply]

theorem cov_sub (p : Law X) (u : X → I) (f g h : X → ℝ) :
    cov p u f (fun x => g x - h x) = fun x => cov p u f g x - cov p u f h x := by
  funext x
  simp only [cov,mul_sub,expect_sub]
  ring

theorem cov_sum (p : Law X) (u : X → I) (f : X → ℝ) (s : Finset J) (G : J → X → ℝ) :
    cov p u f (fun x => ∑ i ∈ s, G i x) = fun x => ∑ i ∈ s, cov p u f (G i) x := by
  funext x
  unfold cov
  rw [expect_sum p u s G,mul_sum,sum_sub_distrib]
  simp only [mul_sum,expect_sum p u s (fun i y => f y * G i y)]

theorem centered_bound (p : Law X) (u : X → I) (hf : ∀ y, |f y| ≤ M) (x : X) :
    |f x - expect p u f x| ≤ 2*M := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (expect_bound p u hf x))

theorem cov_bound (p : Law X) (u : X → I) (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M) (hg : ∀ y, |g y| ≤ B) (x : X) : |cov p u f g x| ≤ M * (2*B) := by
  rw [cov_center]
  refine expect_bound p u ?_ x
  intro y
  rw [abs_mul]
  exact mul_le_mul (hf _) (centered_bound p u hg y) (abs_nonneg _) hM

theorem Moment.cov (h : Moment p k M f) (u : X → I) (hk : 0 < k)
    (hB : 0 ≤ B) (hg : ∀ y, |g y| ≤ B) : Moment p k (2*B*M) (Balance.cov p u f g) := by
  have he := (h.mul (mul_nonneg zero_le_two hB) (centered_bound p u hg)).post hk u
  rw [cov_center]
  exact he.dom fun x => le_of_eq (congrArg abs (expect_congr p u x fun _ _ => mul_comm _ _))

theorem cov_innovation (p q : Law X) (u : X → I) (f : X → ℝ) :
    cov p u f (logChange p q) = cov p u f (innovation p q u) := by
  have h : innovation p q u = (fun x => logChange p q x - score p q u x) := rfl
  rw [h,cov_sub,cov_known p (sees_score p q u)]
  simp

theorem Close.response (h : Close p q k B d) (hk : 0 < k) (u : X → I)
    (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    Moment p k (4*M*charge B d)
      (fun x => expect p u f x - expect q u f x - cov p u f (logChange p q) x) := by
  have hi := (h.entropy hk u).mul hM (expect_bound p u hf)
  refine ((h.linear hk u hM hf).add hi hk).mono (N := 4*M*charge B d) (le_of_eq (by ring))
    |>.dom fun x => le_of_eq (congrArg abs ?_)
  rw [cov_innovation,cov]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
