module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common continuity estimate for changing the observation, the
energy or the test. Each application of the normalized recursion uses
only the raw numerator and denominator errors at the same two inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset PowerSeries UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I J : Type} [Fintype X] {p : Law X} {u : X → I} {v : X → J}
    {n k : ℕ} {A B f g : X → ℝ} {M D ε : ℝ}

def loss (n : ℕ) : ℝ :=
  2*(1 + n * (2 * ((∑ i : Fin n, loss i.val) + ∑ i : Fin n, price i.val)))
termination_by n
decreasing_by exact i.isLt

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h : 0 ≤ ∑ i : Fin n, loss i.val := sum_nonneg fun i _ => ih _ i.isLt
    have h' : 0 ≤ ∑ i : Fin n, price i.val := sum_nonneg fun _ _ => price_nonneg _
    rw [loss]
    positivity

def Near (p : Law X) (u : X → I) (v : X → J) (k n : ℕ) (M D ε : ℝ)
    (A B f g : X → ℝ) : Prop :=
  ∀ i ≤ n, Moment p k (ε*D*M^i) (fun x =>
    coeff i (raw p u A f x) - coeff i (raw p v B g x))

theorem Near.lower (h : Near p u v (2^n*k) n M D ε A B f g) {i : ℕ} (hi : i < n) :
    Near p u v (2^i*(2*k)) i M D ε A B f g := by
  rw [← mul_assoc,← pow_succ]
  exact fun j hj => weaken (h j (hj.trans hi.le)) hi

private theorem term_bound (hk : 0 < k) (hε : 0 ≤ ε) (i : Fin n)
    (ha : Moment p (2^n*(2*k)) M A)
    (hb : Moment p (2^n*(2*k)) M B)
    (hg : Moment p (2^n*(2*k)) D g)
    (hz : Near p u v (2^n*k) n M 1 ε A B 1 1)
    (hr : Moment p (2*k) (loss i.val*ε*D*M^i.val)
      (fun x => response p u i.val A f x - response p v i.val B g x)) :
    Moment p k (2*((∑ j : Fin n, loss j.val) + ∑ j : Fin n, price j.val)*ε*D*M^n)
      (fun x => response p u i.val A f x * coeff (n-i.val) (raw p u A 1 x) -
        response p v i.val B g x * coeff (n-i.val) (raw p v B 1 x)) := by
  have hM := ha.nonneg
  have hD := hg.nonneg
  have h₁ := denominator u (by omega : 0 < 2*k) (weaken ha (Nat.sub_le n i.val))
  have h₂ := moment v (by omega : 0 < 2*k) (weaken hg i.isLt) (weaken hb i.isLt)
  have h₃ := weaken (hz (n-i.val) (Nat.sub_le _ _)) (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)
  rw [pow_one,mul_one] at h₃
  have hl : loss i.val ≤ ∑ j : Fin n, loss j.val := single_le_sum
    (f := fun j : Fin n => loss j.val) (fun _ _ => loss_nonneg _) (mem_univ i)
  have hp : price i.val ≤ ∑ j : Fin n, price j.val := single_le_sum
    (f := fun j : Fin n => price j.val) (fun _ _ => price_nonneg _) (mem_univ i)
  refine (((product hr h₁).add (product h₂ h₃) hk).mono ?_).dom ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hl hp) zero_le_two) hε) hD) (pow_nonneg hM n))
    rw [show M^n = M^i.val*M^(n-i.val) by rw [← pow_add,Nat.add_sub_of_le i.isLt.le]]
    exact le_of_eq (by ring)
  intro x
  exact le_of_eq (congrArg abs (by ring))

theorem continuity (hk : 0 < k) (hε : 0 ≤ ε)
    (ha : Moment p (2^(n+1)*k) M A)
    (hb : Moment p (2^(n+1)*k) M B)
    (hg : Moment p (2^(n+1)*k) D g)
    (hz : Near p u v (2^n*k) n M 1 ε A B 1 1)
    (hf : Near p u v (2^n*k) n M D ε A B f g) :
    Moment p k (loss n*ε*D*M^n)
      (fun x => response p u n A f x - response p v n B g x) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    have hM := ha.nonneg
    have hD := hg.nonneg
    have hl : 0 ≤ ∑ i : Fin n, loss i.val := sum_nonneg fun _ _ => loss_nonneg _
    have hp : 0 ≤ ∑ i : Fin n, price i.val := sum_nonneg fun _ _ => price_nonneg _
    rw [pow_succ,mul_assoc] at ha hb hg
    have hu (i : Fin n) (_ : i ∈ univ) :=
      term_bound hk hε i ha hb hg hz
        (ih i.val i.isLt (by omega) (weaken ha i.isLt) (weaken hb i.isLt) (weaken hg i.isLt)
          (hz.lower i.isLt) (hf.lower i.isLt))
    have h₀ := weaken (hf n le_rfl) (Nat.zero_le _)
    rw [pow_zero,one_mul] at h₀
    have hs := Moment.sum univ hk (by positivity) hu
    refine ((h₀.sub hs hk).mono ?_).dom ?_
    · rw [card_univ,Fintype.card_fin,loss]
      exact le_of_eq (by ring)
    intro x
    rw [division p u n,division p v n,sum_sub_distrib]
    exact le_of_eq (congrArg abs (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end
