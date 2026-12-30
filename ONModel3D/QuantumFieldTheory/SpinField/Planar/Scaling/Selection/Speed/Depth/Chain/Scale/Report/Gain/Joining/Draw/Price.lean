module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Conditional
import Mathlib.Tactic.Ring

/-! The one-step change in mean absolute density is precisely
the finite conditional variation. The true factors telescope
along every attainable record. -/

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

def toll (P : Experiment Ω B A I n) (Q : Law Ω) (j : Fin n) :=
  Trace.cost univ Q.mass (P.full j) (P.mark j) Prod.snd

theorem Regular.charge (h : P.Regular) (Q : Law Ω) (j : Fin n) :
    Q.mean (fun x => |P.ratio Q j x - 1|) = P.toll Q j := by
  let φ (a : (Key B A n × I) × A) :=
    |conditional univ Q.mass (P.short j) (P.mark j) a.1.2 a.2 /
      conditional univ Q.mass (P.full j) (P.mark j) a.1 a.2 - 1|
  have hc := Trace.condition_mean (S := univ) (p := Q.mass) (fun x _ => Q.positive x)
    (P.full j) (P.mark j) φ
  refine hc.symm.trans ?_
  refine sum_congr rfl fun x _ => congrArg (Q.mass x * ·) (sum_congr rfl fun b _ => ?_)
  change P.rate Q j x b * |P.localRate Q j x b / P.rate Q j x b - 1| =
    |P.rate Q j x b-P.localRate Q j x b|
  have ht : 0 ≤ P.rate Q j x b :=
    div_nonneg (sum_nonneg fun w _ => (Q.positive w).le) (mass_pos Q _ _).le
  calc
    _ = |P.rate Q j x b * (P.localRate Q j x b / P.rate Q j x b - 1)| := by
      rw [abs_mul,abs_of_nonneg ht]
    _ = _ := by rw [mul_sub,h.cancel,mul_one,abs_sub_comm]

omit [Fintype A] in
theorem Regular.rate_eq (h : P.Regular) (Q : Law Ω) (j : Fin n) (x : Ω) :
    P.rate Q j x (P.mark j x) =
      Trace.mass univ Q.mass (P.key (j.val+1)) (P.key (j.val+1) x) /
        Trace.mass univ Q.mass (P.key j.val) (P.key j.val x) := by
  exact congrArg₂ (· / ·) (mass_congr Q (fun _ => h.next)) (mass_congr Q (fun _ => h.full_eq))

omit [Fintype A] in
theorem Regular.true_product (h : P.Regular) (Q : Law Ω) (x : Ω) :
    ∏ j, P.rate Q j x (P.mark j x) =
      Q.mass x / Trace.mass univ Q.mass P.start (P.start x) := by
  let p (i : ℕ) := Trace.mass univ Q.mass (P.key i) (P.key i x)
  have ht (i : ℕ) : 0 < p i := mass_pos _ _ _
  have h₁ : p 0 = Trace.mass univ Q.mass P.start (P.start x) := by
    refine mass_congr Q fun w => ?_
    rw [P.key_eq]
    simp
  have h₂ : p n = Q.mass x := by
    unfold p Trace.mass
    rw [sum_filter]
    simp [h.finish.eq_iff]
  simp_rw [h.rate_eq]
  change (∏ j : Fin n, p (j.val+1)/p j.val) = _
  rw [Fin.prod_univ_eq_prod_range (fun i => p (i+1)/p i) n]
  suffices ∀ k, ∏ i ∈ range k, p (i+1)/p i = p k/p 0 by rw [this,h₁,h₂]
  intro k
  induction k with
  | zero => simp [(ht 0).ne']
  | succ k ih =>
    rw [prod_range_succ,ih,mul_comm,div_mul_div_cancel₀ (ht k).ne']

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
