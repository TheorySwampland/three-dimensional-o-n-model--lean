module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bayes

/-! Exact sample and likelihood expansions on the fibres of an
arbitrary finite observation, including a partial disclosure history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset hiding expect
open UniqueCFT.Report
open Meet.Taylor (logChange moment normal numerator actual)
open scoped Classical

variable {X I : Type} [Fintype X] (p q : Law X) (u : X → I)

theorem slice_normal (x : X) :
    normal (slice q u x) (fun z => logChange p q z.val) 1 = weight p u x / weight q u x := by
  change expect q u (fun z => Real.exp (1*logChange p q z)) x = _
  simp only [expect_eq,one_mul,Meet.Taylor.exponential_change,weight]

theorem slice_actual (f : X → ℝ) (x : X) :
    actual (slice q u x) (fun z => logChange p q z.val) (fun z => f z.val) 1 =
      expect p u f x := by
  have hn : numerator (slice q u x) (fun z => logChange p q z.val) (fun z => f z.val) 1 =
      expect q u (fun z => f z * Real.exp (logChange p q z)) x := by
    simp only [numerator,one_mul,expect]
  rw [actual,hn,slice_normal,expect_eq,expect_eq,div_div_div_cancel_right₀ (weight_pos q u x).ne']
  refine congrArg (· / weight p u x) (congrArg (fun F => Meet.Prefix.collect u F (u x))
    (funext fun z => ?_))
  rw [mul_comm (f z),← mul_assoc,Meet.Taylor.exponential_change]

theorem slice_moment (n : ℕ) :
    q.mean (fun x => moment (slice q u x) (fun z => logChange p q z.val) n) =
      moment q (logChange p q) n :=
  expect_mean q u (fun z => (1+Real.exp (logChange p q z))*|logChange p q z|^n)

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre (response)

/-- The ordinary posterior jet, evaluated at parameter one. -/
def posteriorJet (n : ℕ) (E f : X → ℝ) (x : X) :=
  ∑ j ∈ range (n+1), response p u j E f x

/-- The log of the normalizing denominator, through order n+1. -/
def logJet (n : ℕ) (E : X → ℝ) (x : X) :=
  ∑ j ∈ range (n+1), response p u j E E x / (j+1:ℝ)

theorem logJet_eq (n : ℕ) (E : X → ℝ) (x : X) :
    WordJet.read (n+1) (Meet.Taylor.logarithm (slice q u x) (fun z => E z.val)) =
      logJet q u n E x := by
  rw [WordJet.read,sum_range_succ',Meet.Taylor.log_zero,add_zero]
  exact sum_congr rfl fun i _ => Meet.Taylor.log_coeff _ _ i

theorem score_remainder (n : ℕ) {k : ℕ} (hk : 0 < k) :
    q.mean (fun x => |score p q u x - logJet q u n (logChange p q) x|^k) ≤
      Meet.Taylor.logCost n ^ k * moment q (logChange p q) ((n+2)*k) := by
  rw [← slice_moment p q u,← Law.mean_const_mul]
  refine q.mean_mono fun x => ?_
  have h := Meet.Taylor.log_power (slice q u x) (fun z => logChange p q z.val) n hk
  rw [slice_normal,logJet_eq] at h
  exact h

theorem expect_remainder (n : ℕ) {k : ℕ} (hk : 0 < k) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    q.mean (fun x => |expect p u f x - posteriorJet q u n (logChange p q) f x|^k) ≤
      Meet.Taylor.ratioCost n ^ k * moment q (logChange p q) ((n+1)*k) := by
  rw [← slice_moment p q u,← Law.mean_const_mul]
  refine q.mean_mono fun x => ?_
  have h := Meet.Taylor.quotient_power (fun z : ↥(fibre u x) => hf z.val) (slice q u x)
    (fun z => logChange p q z.val) n hk
  rw [slice_actual] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
