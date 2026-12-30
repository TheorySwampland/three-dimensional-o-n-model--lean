module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Price
import Mathlib.Tactic.Ring

/-! Products of the conditional density ratios integrate to one
over each starting record. Their variation in mean is bounded by
the sum of the individual charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

namespace Experiment

variable {Ω B A I : Type} [Fintype Ω] [Fintype A] {n : ℕ}
    {P : Experiment Ω B A I n} {Q : Law Ω} {f g : Ω → ℝ}

def tail (n i : ℕ) := univ.filter fun j : Fin n => i ≤ j.val

theorem tail_zero (n : ℕ) : tail n 0 = univ := by simp [tail]

theorem tail_last (n : ℕ) : tail n n = ∅ := by
  exact filter_eq_empty_iff.mpr fun j _ => not_le.mpr j.isLt

theorem tail_next (j : Fin n) : tail n j.val = insert j (tail n (j.val+1)) := by
  ext a
  simp only [tail,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
  omega

theorem not_next (j : Fin n) : j ∉ tail n (j.val+1) := by simp [tail]

def weight (P : Experiment Ω B A I n) (Q : Law Ω) (i : ℕ) (x : Ω) :=
  ∏ j ∈ tail n i, P.ratio Q j x

omit [Fintype A] in
theorem weight_pos (P : Experiment Ω B A I n) (Q : Law Ω) (i : ℕ) (x : Ω) :
    0 < P.weight Q i x :=
  prod_pos fun j _ => P.ratio_pos Q j x

omit [Fintype A] in
theorem weight_step (P : Experiment Ω B A I n) (Q : Law Ω) (j : Fin n) (x : Ω) :
    P.weight Q j.val x = P.ratio Q j x * P.weight Q (j.val+1) x := by
  rw [weight,tail_next,prod_insert (not_next _)]
  rfl

omit [Fintype A] in
theorem Regular.density (h : P.Regular) (Q : Law Ω) (x : Ω) :
    Q.mass x * P.weight Q 0 x =
      Trace.mass univ Q.mass P.start (P.start x) * ∏ j, P.localRate Q j x (P.mark j x) := by
  rw [weight,tail_zero]
  simp only [ratio,prod_div_distrib,h.true_product]
  rw [div_div_eq_mul_div,mul_div_cancel₀ _ (Q.positive _).ne',mul_comm]

omit [Fintype A] [Fintype Ω] in
theorem Known.mono {i k : ℕ} (hf : P.Known i f) (h : i ≤ k) : P.Known k f :=
  fun _ _ he => hf _ _ (P.key_mono he h)

theorem Regular.normalize (h : P.Regular) (Q : Law Ω) {i : ℕ} (hi : i ≤ n) :
    ∀ f, P.Known i f → Q.mean (fun x => f x * P.weight Q i x) = Q.mean f := by
  induction hi using Nat.decreasingInduction with
  | self => intro f _; simp [weight,tail_last]
  | of_succ i hi ih =>
    intro f hf
    let j : Fin n := ⟨i,hi⟩
    have ht : P.Known (i+1) (fun x => f x * P.ratio Q j x) :=
      fun x z h' => congrArg₂ (· * ·) (hf.mono (Nat.le_succ i) x z h') (h.known_ratio Q j x z h')
    calc
      _ = Q.mean (fun x => (f x * P.ratio Q j x) * P.weight Q (i+1) x) := by
        refine congrArg Q.mean (funext fun x => ?_)
        rw [weight_step P Q j, mul_assoc]
      _ = _ := by
        rw [ih _ ht]
        refine Eq.trans ?_ ((h.moment Q (j := j) (hf.mono (Nat.le_succ i))).trans ?_)
        · exact congrArg Q.mean (funext fun _ => mul_comm _ _)
        exact congrArg Q.mean (funext (h.step_fixed Q (j := j) hf))

theorem Regular.variation (h : P.Regular) (Q : Law Ω) :
    Q.mean (fun x => |P.weight Q 0 x-1|) ≤ ∑ j, P.toll Q j := by
  suffices ∀ i, i ≤ n → Q.mean (fun x => |P.weight Q i x-1|) ≤ ∑ j ∈ tail n i, P.toll Q j by
    simpa only [tail_zero] using this 0 (Nat.zero_le n)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => simp [weight,tail_last]
  | of_succ i hi ih =>
    let j : Fin n := ⟨i,hi⟩
    let a (x : Ω) := |P.ratio Q j x-1|
    have ha : P.Known (i+1) a := by
      intro x z he
      unfold a
      rw [h.known_ratio Q j x z he]
    have hb : ∀ x, |P.weight Q i x-1| ≤
        a x * P.weight Q (i+1) x + |P.weight Q (i+1) x-1| := by
      intro x
      have he : P.weight Q i x-1 = (P.ratio Q j x-1)*P.weight Q (i+1) x +
          (P.weight Q (i+1) x-1) := by
        rw [weight_step P Q j]
        dsimp [j]
        ring
      rw [he]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_of_pos (P.weight_pos Q _ _)]
    refine (Q.mean_mono hb).trans ?_
    rw [Q.mean_add,h.normalize Q hi _ ha,h.charge Q j,tail_next j,sum_insert (not_next _)]
    exact add_le_add le_rfl ih

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
