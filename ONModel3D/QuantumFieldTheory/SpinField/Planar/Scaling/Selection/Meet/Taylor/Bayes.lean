module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Forward
public import UniqueCFT.Lattice.Report.Bayes
import Mathlib.Tactic.Ring

/-! Conditional expansions under two actual laws through the same
private reporting kernel. Averaging the real Taylor errors costs one
symmetric log moment on the original input alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (p q : Law Ω) (K : Ω → Law Γ)

/-- The likelihood is evaluated on the fine alphabet, before any
report is taken or any division by a coarse probability is made. -/
def logChange (x : Ω) := Real.log (p.mass x / q.mass x)

theorem exponential_change (x : Ω) : q.mass x * Real.exp (logChange p q x) = p.mass x := by
  rw [logChange,Real.exp_log (div_pos (p.positive x) (q.positive x)),
    mul_div_cancel₀ _ (q.positive _).ne']

theorem transport (X : Ω → ℝ) :
    q.mean (fun x => X x * Real.exp (logChange p q x)) = p.mean X := by
  unfold Law.mean
  exact sum_congr rfl fun x _ => by
    dsimp only
    rw [mul_comm (X x),← mul_assoc,exponential_change]

theorem mass (y : Γ) :
    normal (q.posterior K y) (logChange p q) 1 = (p.bind K).mass y / (q.bind K).mass y := by
  rw [eq_div_iff ((q.bind K).positive y).ne',mul_comm,normal,Law.posterior_mean]
  simp only [one_mul]
  exact transport p q (fun x => (K x).mass y)

theorem conditioned (y : Γ) (X : Ω → ℝ) :
    actual (q.posterior K y) (logChange p q) X 1 = (p.posterior K y).mean X := by
  rw [actual,mass,div_div_eq_mul_div,div_eq_iff ((p.bind K).positive y).ne',
    mul_comm,mul_comm _ ((p.bind K).mass y),numerator,Law.posterior_mean,Law.posterior_mean]
  simp only [one_mul,← mul_assoc]
  exact transport p q (fun x => (K x).mass y * X x)

theorem symmetric (m : ℕ) :
    moment q (logChange p q) m =
      q.mean (fun x => |logChange p q x|^m) + p.mean (fun x => |logChange p q x|^m) := by
  rw [← transport p q (fun x => |logChange p q x|^m),← Law.mean_add,moment]
  exact congrArg q.mean (funext fun x => by ring)

theorem integrated (m : ℕ) :
    (q.bind K).mean (fun y => moment (q.posterior K y) (logChange p q) m) =
      moment q (logChange p q) m :=
  q.posterior_average K _

/-- Real log changes at the next layer, in the actual reference
law, including the atoms where the likelihood is very small. -/
theorem forward (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (q.bind K).mean (fun y => |logChange (p.bind K) (q.bind K) y -
      WordJet.read (n+1) (logarithm (q.posterior K y) (logChange p q))|^d) ≤
      logCost n ^ d * moment q (logChange p q) ((n+2)*d) := by
  rw [← integrated p q K,← Law.mean_const_mul]
  apply Law.mean_mono
  intro y
  have h := log_power (q.posterior K y) (logChange p q) n hd
  rw [mass] at h
  exact h

/-- The same log moment, order and fine alphabet control the true
reverse step. The fine test may depend on the coarse result. -/
theorem backward (n : ℕ) {d : ℕ} (hd : 0 < d) {X : Γ → Ω → ℝ}
    (hX : ∀ y x, |X y x| ≤ 1) :
    (q.bind K).mean (fun y => |(p.posterior K y).mean (X y) -
      WordJet.read n (response (q.posterior K y) (logChange p q) (X y))|^d) ≤
      ratioCost n ^ d * moment q (logChange p q) ((n+1)*d) := by
  rw [← integrated p q K,← Law.mean_const_mul]
  apply Law.mean_mono
  intro y
  have h := quotient_power (hX y) (q.posterior K y) (logChange p q) n hd
  rw [conditioned] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
