module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On any finite set containing the sites, the same direct product has a uniform exponential price. This pays for translating one entire word before comparing individual rounded positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter outer)
open Relay.Positive (divisor)
open Survey (extentBox)
open Exchange.Lift (read at_site)
open Exchange.Cost (Rate)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {a b : Signal.Mark}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Rate k}


variable [Nonempty A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v c : ι → Signal.Mark} {hb : Baseline U s (-(j:ℤ))}
    {hc : Meet.Mixing.Interior K}

omit [Nonempty A] in
theorem Calibrated.direct (h : Calibrated hc hb lab x p n₀ P ρ)
    (ha : Place m j n₀ ρ a) (y : A) :
    testNorm k 1 (Shift.direct lab U s j x a y) ≤ exp ((p.high+p.cap)*j) := by
  have he : Near m a a := ⟨rfl,by rw [sub_self,norm_zero]; positivity⟩
  obtain ⟨f,g,hfg,_⟩ := h.point ha he.parent
  have hh := hfg.fine.weak.left.bound (fun _ => y)
  rw [Expense.point_report] at hh
  refine (Exchange.Assembly.expand _ p.positive k j).trans
    ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_)
  rw [Rate.M,← exp_add,add_mul]

omit [DecidableEq ι] [Nonempty A] in
theorem Calibrated.bound (h : Calibrated hc hb lab x p n₀ P ρ)
    (hu : Scene m j n₀ ρ u) (hP : Fintype.card ι ≤ P)
    {T : Finset Site} (hv : ∀ i, (v i).1 ∈ T) (he : ∀ i, (u i).2 = (v i).2) (y : ↥T → A) :
    testNorm k 1 (word lab U s j x v hv y) ≤ exp ((P*(p.high+p.cap))*j) := by
  let r := exp ((p.high+p.cap)*j)
  have hr : 1 ≤ r := one_le_exp_iff.mpr (mul_nonneg
    (add_nonneg p.positive.le p.cap_pos.le) (Nat.cast_nonneg _))
  have hh (i : ι) : testNorm k 1 (Shift.direct lab U s j x (v i) (y ⟨(v i).1,hv i⟩)) ≤ r := by
    have he' : Shift.direct lab U s j x (v i) = Shift.direct lab U s j x (u i) := by
      unfold Shift.direct
      rw [← he i]
    rw [he']
    exact h.direct (hu.place i) _
  unfold word
  refine (WordJet.prod_le (test_one k 1).le univ _ (B := fun _ => r) (fun i _ => hh i)).trans ?_
  rw [prod_const,card_univ]
  exact (pow_le_pow_right₀ hr hP).trans_eq (by unfold r; rw [← exp_natCast_mul,mul_assoc])

def radius (m j : ℕ) := 12*width m^(2*j+1)

def budget (m : ℕ) := 24 + 3*width m

theorem extent (m j : ℕ) : extentBox m j ≤ radius m j := by
  refine le_trans (b := 12*width m^(j+1)) ?_ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (width_pos _) (by omega)))
  rw [extentBox,pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_right _ (by have := width_pos m; omega)

theorem radius_le (m : ℕ) (hj : 1 ≤ j) : 2*(radius m j:ℝ) ≤ exp (budget m*(j:ℝ)) := by
  have h₀ : (width m:ℝ) ≤ exp (width m) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₁ : (24:ℝ) ≤ exp 24 :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [radius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← mul_assoc,show (2:ℝ)*12 = 24 by norm_num]
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ (2*j+1))
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp,budget]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have hj' := Nat.one_le_cast (α := ℝ) |>.mpr hj
  linarith only [hj',mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) (width m))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
