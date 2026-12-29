module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical MeasureTheory Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {Δ A C : ℝ} {i B : ℕ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 21)] (e : OrthonormalBasis κ ℝ (low Q Δ 21))
    (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)

def includeAt {r t : ℕ} (h : r ≤ t) (X : Test r) : Test t :=
  ⟨X.val,X.property.1,dependsOn_box_mono h X.property.2⟩

/-- The local read is left on its original sites when passed to a
larger cube. The next subtraction uses the Gram on that new cube. -/
def advance (hB : 1 ≤ B) (X : Test i) : ∀ n : ℕ, Test (B^n*i)
  | 0 => includeAt (by simp) X
  | n+1 =>
    includeAt (by rw [pow_succ',mul_assoc]; exact Nat.le_mul_of_pos_left _ hB)
      (erase e ν (F (B^n*i)) (G (B^n*i)) (advance hB X n))

theorem advance_succ (hB : 1 ≤ B) (X : Test i) (n : ℕ) :
    (advance e F G (ν := ν) hB X (n+1)).val =
      (erase e ν (F (B^n*i)) (G (B^n*i)) (advance e F G (ν := ν) hB X n)).val := by
  rw [advance]
  rfl

def packet (hB : 1 ≤ B) (X : Test i) (n : ℕ) : Test (B^n*i) :=
  erase e ν (F (B^n*i)) (G (B^n*i)) (advance e F G (ν := ν) hB X n)

theorem advance_prediction (hB : 1 ≤ B) (X : Test i) (n : ℕ)
    (h : ∀ k < n, Effective e ν A C B (B^k*i) (F (B^k*i)) (G (B^k*i))) :
    prediction (advance e F G (ν := ν) hB X n).val (B^n*i) ≤
      (((B:ℝ)⁻¹)^20)^n * prediction X.val i := by
  induction n with
  | zero =>
    rw [advance]
    simp only [includeAt,pow_zero,one_mul,le_refl]
  | succ n ih =>
    rw [advance_succ]
    have hv := (h n (Nat.lt_succ_self n)).step (advance e F G (ν := ν) hB X n)
    rw [show B^(n+1)*i = B*(B^n*i) by rw [pow_succ',mul_assoc],
      pow_succ' (((B:ℝ)⁻¹)^20),mul_assoc (((B:ℝ)⁻¹)^20)]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (by positivity))

/-- A chain containing n+1 marks pays only one terminal wall factor. -/
theorem packet_prediction (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 1 ≤ B) (X : Test i) (n : ℕ)
    (h : ∀ k ≤ n, Effective e ν A C B (B^k*i) (F (B^k*i)) (G (B^k*i))) :
    prediction (packet e F G (ν := ν) hB X n).val (B^n*i) ≤
      (1+2*(2*C+1)*A) * (((B:ℝ)⁻¹)^20)^n * prediction X.val i := by
  rw [mul_assoc]
  exact ((h n le_rfl).last e _).trans (mul_le_mul_of_nonneg_left
    (advance_prediction e F G hB X n fun k hk => h k hk.le) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
