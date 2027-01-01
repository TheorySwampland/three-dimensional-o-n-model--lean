module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Density.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Uniform
import Mathlib.Tactic.Ring

/-! Use one fixed density exponent for a translated sheet, including the base row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Real Reference Meet
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n j N B C M K : ℕ} {e : Site} {x : X} {S : Finset Site}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {D Z H δ : ℝ}

open PowerSeries
open Ancestor (translated translated_moment BaseRow)
open Ancestor (extend_window translated_box wider_offset)

def RowCost (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (k C m : ℕ) : Prop :=
  ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → ∀ N : ℕ, (N:ℝ) ≤ exp (B*window a s) →
    ∀ S ⊆ box N, ∀ x : X, ‖x‖ ≤ 1 →
      (∑ y, entries (q s i) S y * |U i S y s k (fun _ => x) / entries (q s i) S y|^m)
        ≤ exp ((C:ℝ)*(B+1:ℝ)*window a s)

theorem row_cost (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hz : BaseRow l T q U) (hd : Integrability.PolynomialPanel l a T q U) (k m : ℕ) :
    ∃ C, RowCost l a T q U k C m := by
  cases k with
  | zero =>
    refine ⟨0,fun B => ?_⟩
    unfold BaseRow at hz
    filter_upwards [hz] with s h i _ h₁ h₂ n _ S _ x _
    simp only [h i h₁ h₂,div_self (hq _ _ _ _).ne', abs_one, one_pow, mul_one,
      Reading.total, Nat.cast_zero, zero_mul, exp_zero, le_refl]
  | succ k =>
    obtain ⟨C,hC⟩ := hd k m
    refine ⟨C,fun B => ?_⟩
    filter_upwards [hC B] with s h i hi h₁ h₂ n hn S hS x hx
    exact h i hi h₁ h₂ n hn S hS (fun _ => x) (fun _ => hx)

theorem RowCost.moved (h : RowCost l a T q U k C 2) (ha : PositiveScale l a)
    (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hh : ∀ s i, Homogeneous (q s i)) (B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s →
    (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
    let N := ⌈exp (B*window a s)⌉₊
    ∀ v : Site, ‖v‖ ≤ 1 → (table (q s i) (hq s i) (box (4*N))).mean
      (fun y => |coeff k (translated (q s i) (U i) s x v (box (4*N)) y)|^2)
        ≤ exp ((C:ℝ)*(B+2:ℝ)*window a s) := by
  filter_upwards [h (B+1),ha.large,extend_window ha B] with s hs hL hw i hi h₁ h₂ x hx
  intro N v hv
  refine (translated_moment (U i) s x (hq s i) (hh s i) v (box (4*N)) k 2).trans_le ?_
  refine (hs i (wider_offset hL hi) h₁ h₂ (1+4*N) hw _ (translated_box hv N) x hx).trans_eq ?_
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
