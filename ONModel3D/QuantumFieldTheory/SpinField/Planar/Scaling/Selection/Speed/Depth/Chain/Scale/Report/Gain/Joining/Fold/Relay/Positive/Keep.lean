module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the independent budgets for the true terminal test and
the later absorption. The latter can shrink the testing radius after
both the inverse roots and the required rate have been fixed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Budget

open Critical Real PowerSeries WordJet TreeJet
open Exchange.Cost (Rate)
open Layout (Readout)
open scoped Classical

variable {A I J : Type} {m N j k : ℕ} {ρ : Spacing} {p : Rate k} {δ ε D χ B : ℝ}
    (h : Budget p j B D ε χ)

include h

theorem keep
    {g : Readout A ℝ m N j ρ} {f : Readout A Direction m N j ρ}
    {a : Signal.Mark} (hz : ∀ o, coeff 0 (f a o) = g a o)
    (hf : ∀ o, testNorm k (p.s j) (f a o) ≤ 6*p.B j) :
    select k (Arm.test ε k j) χ g f a = f a := by
  have ht : exp (-p.low*j) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.low_pos.le)
      (Nat.cast_nonneg _))
  exact select_eq (exp_pos _).le (exp_pos _).le (exp_pos _).le ht h.variation h.small hz hf

variable [Fintype A] [Fintype I] [Fintype J] {S : Finset Site} {U : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {u : I → Direction}
local notation "f" => reading Q T V k (p.s j) δ (p.B j) u

theorem direct_bound
    (hv : ∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ B) :
    ∀ o, testNorm k (p.s j) ((f) o) ≤ 6*p.B j :=
  reading_bound (fun o => (hv o).trans h.fit) _ _ _

theorem direct_leg (hs : Passage Q k (p.s j) δ (p.τ j) U T V)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hm : ∀ i, testNorm k (p.s j) (u i) ≤ p.M j)
    (hv : ∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ B)
    (hr : Removed h.late.bounds Q T V δ u) :
    Leg Q T V U k 1 (exp ((p.cap+2)*j)) (exp (-D*j)) u f := by
  have he := leg (q := h.late.bounds) hs hd hu hm (fun o => (hv o).trans h.fit)
    (le_trans hr h.retained) h.direct
  refine (he.unit p.low_pos).mono (Set.Subset.refl _) h.price (le_of_eq ?_)
  rw [← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Budget
