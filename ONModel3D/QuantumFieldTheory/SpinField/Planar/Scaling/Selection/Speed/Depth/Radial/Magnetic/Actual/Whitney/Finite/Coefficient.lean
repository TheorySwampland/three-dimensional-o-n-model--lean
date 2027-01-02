module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control unnormalized coefficients from an ordinary power moment, without an exponential moment at either posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w M : ℝ}

theorem lower (h : Moment q I (4*w) H) (hw : 0 < w) (hn : n ≤ I) :
    q.mean (fun x => |H x|^n) ≤ (8*w)^n := by
  by_cases h₀ : n = 0
  · simp only [h₀,pow_zero,Law.mean_const,le_refl]
  have he := (h.lower (by positivity) (Nat.pos_of_ne_zero h₀) hn).bound
  rwa [show 2*(4*w) = 8*w by ring] at he

theorem plain (h : Moment q I (4*w) H) (hw : 0 < w) (hn : n ≤ I)
    (hf : ∀ x, |f x| ≤ M) (hM : 0 ≤ M) :
    |coeff n (series q H f)| ≤ M * (8*w)^n := by
  rw [Meet.Taylor.series_coeff]
  refine (q.abs_mean_le _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower h hw hn) hM)
  rw [← q.mean_const_mul]
  refine q.mean_mono fun x => ?_
  rw [abs_mul]
  exact mul_le_mul (hf x) (Meet.Taylor.factorial_le ..) (abs_nonneg _) hM

theorem normalizer (h : Moment q I (4*w) H) (hw : 0 < w) (hn : n ≤ I) :
    |coeff n (partition q H)| ≤ (8*w)^n := by
  simpa only [partition,one_mul] using
    plain h hw hn (f := (1:X → ℝ)) (M := 1) (fun _ => by simp) zero_le_one

theorem expand_bound (h : Moment q I (4*w) H) (hw : 0 < w) (hn : n ≤ I)
    (hf : ∀ x, |f x| ≤ M) (hM : 0 ≤ M) :
    |coeff n (response q H f)| ≤ 3^n * (M * (8*w)^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Meet.Taylor.recursion]
    refine (abs_sub _ _).trans ((add_le_add (plain h hw hn hf hM)
      (abs_sum_le_sum_abs _ _)).trans ?_)
    rw [← Meet.Taylor.cost n,add_mul,one_mul,sum_mul]
    refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [abs_mul]
    refine (mul_le_mul (ih j hj' (hj'.le.trans hn))
      (normalizer h hw ((Nat.sub_le n j).trans hn)) (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = 3^j * (M * (8*w)^n) := by
        rw [mul_assoc,mul_assoc M,← pow_add,Nat.add_sub_of_le hj'.le]
      _ ≤ _ := by
        rw [mul_assoc (2:ℝ)]
        exact le_mul_of_one_le_left (by positivity) one_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
