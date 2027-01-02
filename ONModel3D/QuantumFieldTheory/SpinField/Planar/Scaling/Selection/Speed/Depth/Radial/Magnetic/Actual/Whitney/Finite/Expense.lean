module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At each observed value keep the full raw moment and both sets of finite errors, measured in common units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w ε : ℝ}

def gap (d i : ℕ) (p q : Law X) (H V f : X → ℝ) :=
  p.mean (V^i*f) - read d (response q H (V^i*f))

def expense (d I : ℕ) (p q : Law X) (H V f : X → ℝ) (ε : ℝ) :=
  ∑ i ∈ range (d+1), (|gap d i p q H V f| / ε^(d-1))^I

def score (d I : ℕ) (p q : Law X) (H V f : X → ℝ) (ε : ℝ) :=
  ε^I + q.mean (fun x => |H x|^I) +
    expense d I p q H V 1 ε + expense d I p q H V f ε

theorem expense_nonneg (p q : Law X) (H V f : X → ℝ) (d I : ℕ) (he : 0 < ε) :
    0 ≤ expense d I p q H V f ε :=
  sum_nonneg fun _ _ => by positivity

theorem score_bounds (p q : Law X) (H V f : X → ℝ) (d I : ℕ) (he : 0 < ε) :
    ε^I ≤ score d I p q H V f ε ∧
    q.mean (fun x => |H x|^I) ≤ score d I p q H V f ε ∧
    expense d I p q H V 1 ε ≤ score d I p q H V f ε ∧
    expense d I p q H V f ε ≤ score d I p q H V f ε := by
  have hh : 0 ≤ q.mean (fun x => |H x|^I) := q.mean_nonneg fun _ => by positivity
  have hf := expense_nonneg p q H V f d I he
  have hg := expense_nonneg p q H V 1 d I he
  unfold score
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [pow_pos he I,hh,hf,hg]

omit [Fintype X] in
theorem recover_le {a b : ℝ} (hb : 0 ≤ b) (hI : 0 < I) (h : a^I ≤ b^I) : a ≤ b :=
  le_of_not_gt fun hn => h.not_gt (pow_lt_pow_left₀ hn hb hI.ne')

theorem recover (hI : 0 < I) (hd : 1 ≤ d) (he : 0 < ε) (hw : ε ≤ w)
    (h : expense d I p q H V f ε ≤ w^I) : Accurate p q H V f d w := by
  intro i hi
  have hg : (|gap d i p q H V f| / ε^(d-1))^I ≤ expense d I p q H V f ε :=
    single_le_sum (f := fun j => (|gap d j p q H V f| / ε^(d-1))^I)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hw' := he.trans_le hw
  have hb := (div_le_iff₀ (pow_pos he (d-1))).mp (recover_le hw'.le hI (hg.trans h))
  refine hb.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hw _) hw'.le).trans_eq ?_)
  rw [← pow_succ',Nat.sub_add_cancel hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
