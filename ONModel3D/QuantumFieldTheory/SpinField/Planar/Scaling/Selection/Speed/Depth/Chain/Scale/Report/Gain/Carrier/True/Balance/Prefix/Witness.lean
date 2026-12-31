module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Estimate
import Mathlib.Tactic.Positivity

/-! A bounded test using one additional letter is a sum of bounded tests on the old record times indicators of that letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open scoped Classical

variable {X I J B : Type} [Fintype X] [Fintype B] {p : Law X}
    {u : X → I} {v : X → J} {b : X → B} {g F : X → ℝ} {M ε ρ : ℝ} {k : ℕ}

def witness (u : X → I) (b : X → B) (g : X → ℝ) (a : B) (x : X) :=
  if h : ∃ y, u y = u x ∧ b y = a then g h.choose else 0

section
omit [Fintype B]

theorem witness_sees (u : X → I) (b : X → B) (g : X → ℝ) (a : B) :
    Sees u (witness u b g a) := by
  intro x y h
  simp only [witness,h]

theorem witness_bound (u : X → I) (b : X → B) (hg : ∀ x, |g x| ≤ 1) (a : B) (x : X) :
    |witness u b g a x| ≤ 1 := by
  unfold witness
  split
  · exact hg _
  simp

end

theorem witness_sum (hg : Sees (fun z => (u z,b z)) g) (x : X) :
    ∑ a, output b x a * witness u b g a x = g x := by
  have h : ∃ y, u y = u x ∧ b y = b x := ⟨x,rfl,rfl⟩
  simp only [output,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [witness,dite_eq_left h]
  exact hg (Prod.ext h.choose_spec.1 h.choose_spec.2)

theorem witness_mean (p : Law X) (F : X → ℝ) (hg : Sees (fun z => (u z,b z)) g) :
    p.mean (fun x => (F x - expect p u F x)*g x) =
      ∑ a, p.mean (fun x => cov p u (fun y => output b y a) F x * witness u b g a x) := by
  let Z (a : B) (x : X) := output b x a * (F x - expect p u F x)
  have h (x : X) : (F x - expect p u F x)*g x =
      ∑ a, Z a x * witness u b g a x := by
    rw [← witness_sum hg x,mul_sum]
    exact sum_congr rfl fun a _ => by unfold Z; ac_rfl
  rw [funext h,p.mean_sum univ (fun a x => Z a x * witness u b g a x)]
  exact sum_congr rfl fun a _ => by
    rw [cov_center]
    exact mean_pull p (witness_sees u b g a) (Z a)

theorem witness_gain (p : Law X) (u : X → I) (b : X → B) (F : X → ℝ)
    (hc : ∀ a, p.mean (fun x => |cov p u (fun z => output b z a) F x|) ≤ ε) :
    p.mean (fun x => |expect p (fun z => (u z,b z)) F x - expect p u F x|) ≤
      (Fintype.card B:ℝ)*ε := by
  have hu : Sees (fun z => (u z,b z)) (expect p u F) :=
    fun _ _ e => sees_expect p u F (congrArg Prod.fst e)
  have he (x) : expect p (fun z => (u z,b z)) F x - expect p u F x =
      expect p (fun z => (u z,b z)) (fun y => F y - expect p u F y) x :=
    congrFun (expect_offset p _ F hu).symm x
  simp only [he]
  refine dual_mean _ _ _ fun g hg hb => ?_
  rw [witness_mean p F hg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => le_trans ?_ (hc a)
  unfold Law.mean
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_pos (p.positive x),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (witness_bound _ _ hb _ _))
    (p.positive x).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
