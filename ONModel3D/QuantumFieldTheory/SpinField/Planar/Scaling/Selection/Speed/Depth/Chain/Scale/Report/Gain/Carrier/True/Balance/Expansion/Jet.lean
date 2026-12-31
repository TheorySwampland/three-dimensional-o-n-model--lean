module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! One high moment of the fine log change prices all prefix scores
and all conditional predictions through the same finite degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset hiding expect
open UniqueCFT.Report
open Meet.Taylor (logChange moment logCost ratioCost)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X] {p q : Law X} {f g : X → ℝ}
    {P : Precision} {k n i j : ℕ} {a B M : ℝ}

def responseLinear (p : Law X) (u : X → I) (n : ℕ) (E : X → ℝ) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f := Fibre.response p u n E f
  map_add' f g := by
    funext x
    have he := Meet.Correction.response_add (slice p u x) (fun y => E y.val)
      (fun y => f y.val) (fun y => g y.val)
    exact (congrArg (PowerSeries.coeff n) he).trans (map_add _ _ _)
  map_smul' c f := by
    funext x
    have he := Meet.Correction.response_smul (slice p u x) (fun y => E y.val)
      (fun y => f y.val) c
    exact (congrArg (PowerSeries.coeff n) he).trans (map_smul _ _ _)

theorem responseLinear_apply (p : Law X) (u : X → I) (n : ℕ) (E f : X → ℝ) :
    responseLinear p u n E f = Fibre.response p u n E f := rfl

theorem posteriorJet_smul (p : Law X) (u : X → I) (n : ℕ) (E f : X → ℝ) (c : ℝ) (x : X) :
    posteriorJet p u n E (c • f) x = c * posteriorJet p u n E f x := by
  simp only [posteriorJet,← responseLinear_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem expect_smul (p : Law X) (u : X → I) (f : X → ℝ) (c : ℝ) (x : X) :
    expect p u (c • f) x = c * expect p u f x :=
  Law.mean_const_mul (slice p u x) c (fun y => f y.val)

/-- The moment order controls both jets through degree n+1. -/
structure JetClose (P : Precision) (n k : ℕ) (p q : Law X) : Prop where
  pos : 0 < k
  log : 2*logCost n ≤ P.H
  ratio : 2*ratioCost (n+1) ≤ P.H
  small : moment q (logChange p q) ((n+2)*k) ≤ 2*P.E^k

theorem Close.jet (h : Close p q ((n+2)*k) B a) (hk : 0 < k)
    (hl : 2*logCost n ≤ P.H) (hr : 2*ratioCost (n+1) ≤ P.H) (ha₀ : 0 < a) (ha : (2*a)^(n+2) ≤ P.E) :
    JetClose P n k p q := by
  have he := pow_le_pow_left₀ (pow_nonneg (mul_nonneg zero_le_two h.left.nonneg) _) ha k
  rw [← pow_mul] at he
  refine ⟨hk,hl,hr,?_⟩
  rw [Meet.Taylor.symmetric,two_mul]
  exact add_le_add ((h.right.lower ha₀ (by positivity : 0 < (n+2)*k) (by omega)).bound.trans he) ((h.left.lower ha₀ (by positivity : 0 < (n+2)*k) (by omega)).bound.trans he)

theorem JetClose.price (h : JetClose P n k p q) (hM : 0 ≤ M) (hu : 2*M ≤ P.H)
    (hf : q.mean (fun x => |f x|^k) ≤ M^k*moment q (logChange p q) ((n+2)*k)) :
    Moment q k (P.err 1) f := by
  refine ⟨P.err_nonneg _,hf.trans ?_⟩
  rw [Precision.err,pow_one,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left h.small (pow_nonneg hM _)) ?_
  rw [← mul_assoc,mul_comm (M^k)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg P.positive.le _)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg zero_le_two hM) hu k)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) h.pos.ne') (pow_nonneg hM _)

theorem JetClose.score (h : JetClose P n k p q) (u : X → I) :
    Moment q k (P.err 1) (fun x => Balance.score p q u x - logJet q u n (logChange p q) x) :=
  h.price (M := logCost n) (by unfold logCost; positivity) h.log (score_remainder p q u n h.pos)

theorem JetClose.posterior (h : JetClose P n k p q) (u : X → I) (hf : ∀ x, |f x| ≤ M)
    (hM : 0 < M) :
    Moment q k (M*P.err 1)
      (fun x => expect p u f x - posteriorJet q u (n+1) (logChange p q) f x) := by
  let g := M⁻¹ • f
  have hg (x) : |g x| ≤ 1 := by
    rw [show g x = M⁻¹ * f x from rfl,abs_mul,abs_of_pos (inv_pos.mpr hM),inv_mul_le_iff₀ hM,mul_one]
    exact hf x
  have ht : Moment q k (P.err 1)
      (fun x => expect p u g x - posteriorJet q u (n+1) (logChange p q) g x) :=
    h.price (M := ratioCost (n+1)) (by unfold ratioCost; positivity) h.ratio (expect_remainder p q u (n+1) h.pos hg)
  refine (ht.mul (g := fun _ => M) hM.le (fun _ => (abs_of_pos hM).le)).dom fun x => ?_
  have he : f = M • g := (smul_inv_smul₀ hM.ne' f).symm
  rw [he,expect_smul,posteriorJet_smul,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
