module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Make the true-table second moment uniform over a finite number of orders, including the base law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Reference Meet Filter Real
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {B M k : ℕ} {D H : ℝ}

def BaseRow (l : Filter ℕ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ S y (x : X), U i S y s 0 (fun _ => x) = entries (q s i) S y

def FullRow (q : Letters A) (U : Reference.Expansion ℕ A X) (s j : ℕ) (x : X)
    (S : Finset Site) :=
  ∑ y, entries q S y * |U S y s j (fun _ => x) / entries q S y|^2

def WholeAt (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (q : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X)
    (B k : ℕ) (D : ℝ) :=
  ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → ∀ n : ℕ, (n:ℝ) ≤ exp (B*window a s) →
    ∀ S ⊆ box n, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ j ≤ k, FullRow (q s i) (U i) s j x S ≤ exp (D*window a s)

variable [MeasurableSingletonClass A]

theorem row_bound (ha : PositiveScale l a)
    (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hz : BaseRow l T q U) (h : Integrability.Whole l a T q U) (B k : ℕ) :
    ∃ D ≥ (0:ℝ), WholeAt l a T q U B k D := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    unfold WholeAt
    unfold BaseRow at hz
    filter_upwards [hz] with s hs i _ h₁ h₂ n _ S _ x _ j hj
    rw [Nat.eq_zero_of_le_zero hj,zero_mul,exp_zero,FullRow]
    simp only [hs i h₁ h₂ S,div_self (hq _ _ _ _).ne',abs_one,one_pow,
      mul_one,Reading.total,le_refl]
  | succ k ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨C,_,hc⟩ := h k 2 B
    refine ⟨max D C,hD.trans (le_max_left _ _),?_⟩
    unfold WholeAt at hd ⊢
    filter_upwards [ha.large,hd,hc] with s hs hd hc i hi h₁ h₂ n hn S hS x hx j hj
    have hh {r : ℝ} (hr : r ≤ max D C) :
        exp (r*window a s) ≤ exp (max D C*window a s) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hs))
    rcases hj.eq_or_lt with rfl|hj
    · exact (hc i hi h₁ h₂ n hn S hS (fun _ => x) (fun _ => hx)).trans
        (hh (le_max_right _ _))
    exact (hd i hi h₁ h₂ n hn S hS x hx j (Nat.le_of_lt_succ hj)).trans
      (hh (le_max_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
