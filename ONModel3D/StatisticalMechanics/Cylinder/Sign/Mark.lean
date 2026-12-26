module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Equation
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Spread
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Griffiths
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Kernel
import Mathlib.Tactic

/-! The marked-path representation and the conditional sign means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (energy spread switch load)
open Stiffness

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

theorem spread_eq (A : I → I → ℝ) (c : I → ℝ) (F : (I → ℝ) → ℝ) (x : I → ℝ) :
    spread (fun y => F y * Real.exp (energy A y + load c y)) x =
      Mark.signSum A c (fun s => F (Wick.signed s x)) x := by
  have h : Fintype.card ℤˣ = 2 := by decide
  rw [spread, Fintype.card_fun, h, Nat.cast_pow, Nat.cast_ofNat, Mark.signSum, div_eq_inv_mul]
  rfl

theorem mass_mark (A : I → I → ℝ) (c : I → ℝ) : mass A c = Mark.mass A c := by
  funext x
  rw [mass_eq, Mark.mass, ← spread_eq A c (fun _ => 1)]
  simp only [one_mul]

theorem first_path (hs : ∀ i j, A i j = A j i) (i : I) :
    first A c i = Wick.path A (fun j x => c j * mass A c x) i :=
  Wick.path_unique (fun _ => continuous_const.mul continuous_mass) continuous_first (first_eq hs) i

theorem entry_path (hs : ∀ i j, A i j = A j i) (i j : I) :
    entry A c i j = Wick.path A (fun k x => c k * first A c j x) i :=
  Wick.path_unique (fun _ => continuous_const.mul (continuous_first j))
    (fun k => continuous_entry k j) (fun k => entry_eq hs k j) i

theorem first_mark (hs : ∀ i j, A i j = A j i) (i : I) (x : I → ℝ) :
    first A c i x = x i * Mark.marked A c c i x := by
  rw [first_path hs, mass_mark]
  exact Mark.path_eq_marked i x

theorem m_sign (hs : ∀ i j, A i j = A j i) (x : I → ℝ) (i : I) :
    m A c x i = x i * Mark.signMean A c (Stiffness.Color.word (Pi.single i 1)) x := by
  rw [m, first_mark hs, mass_mark, Mark.marked_own hs, Mark.signMean, mul_div_assoc]
  rw [funext (Color.word_single i)]

theorem abs_m_le (hs : ∀ i j, A i j = A j i) (x : I → ℝ) (i : I) :
    |m A c x i| ≤ |x i| := by
  rw [m_sign hs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
  · have h := Mark.signMean_le_one (J := A) (ℓ := c)
      (f := fun ε => (-1) * Color.word (Pi.single i 1) ε) (fun ε => by
        rw [Color.word_single]
        rcases Int.units_eq_one_or (ε i) with he | he <;> simp [he]) x
    rw [Mark.signMean, Mark.signSum_const_mul, mul_div_assoc, ← Mark.signMean] at h
    linarith
  exact Mark.signMean_le_one (fun ε => by rw [Color.word_single]; exact Mark.unit_le_one _) x

theorem m_mono (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) {x y : I → ℝ} (hxy : ∀ i, |x i| ≤ y i) (i : I) :
    m A c x i ≤ m A c y i := by
  rw [m_sign hs, m_sign hs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hxy i) (Color.abs_word_le
    (fun i j => (abs_of_nonneg (hA i j)).le)
    (fun i => (abs_of_nonneg (hc i)).le) hxy _) (abs_nonneg _)
      ((abs_nonneg _).trans (hxy i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
