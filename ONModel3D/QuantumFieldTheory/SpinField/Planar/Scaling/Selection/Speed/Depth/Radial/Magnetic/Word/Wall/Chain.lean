module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Chain
import Mathlib.Tactic.Positivity

/-! A chain of lattice marks keeps its full contraction on the
interior steps. The final subtraction stays at the last radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row channel erase erase_price erase_pair)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {Δ A C b d : ℝ} {i B : ℕ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)

/-- The partial chain, ready for the next mark. -/
def advance (hB : 1 ≤ B) (X : Test i) : ∀ n : ℕ, Test (B^n*i)
  | 0 => Eliminate.Wall.includeAt (by simp) X
  | n+1 => Eliminate.Wall.includeAt (by rw [pow_succ',mul_assoc]; exact Nat.le_mul_of_pos_left _ hB)
      (erase e ν (F (B^n*i)) (G (B^n*i)) (advance hB X n))

/-- A nonempty chain with n interior steps and one last mark. -/
def packet (hB : 1 ≤ B) (X : Test i) (n : ℕ) : Test (B^n*i) :=
  erase e ν (F (B^n*i)) (G (B^n*i)) (advance e F G (ν := ν) hB X n)

theorem advance_succ (hB : 1 ≤ B) (X : Test i) (n : ℕ) :
    (advance e F G (ν := ν) hB X (n+1)).val = (packet e F G (ν := ν) hB X n).val := by
  rw [advance]
  rfl

theorem advance_bound (hB : 1 ≤ B) (X : Test i) (n : ℕ)
    (h : ∀ k < n, Height.Effective e ν A C b B (B^k*i) (F (B^k*i)) (G (B^k*i))) :
    prediction (advance e F G (ν := ν) hB X n).val (B^n*i) ≤
      ((B:ℝ)^(-b))^n * prediction X.val i := by
  induction n with
  | zero =>
    rw [advance]
    simp only [Eliminate.Wall.includeAt,pow_zero,one_mul,le_refl]
  | succ n ih =>
    rw [advance_succ,show B^(n+1)*i = B*(B^n*i) by rw [pow_succ',mul_assoc],
      pow_succ' ((B:ℝ)^(-b)),mul_assoc ((B:ℝ)^(-b))]
    exact ((h n (Nat.lt_succ_self n)).step (advance e F G (ν := ν) hB X n)).trans
      (mul_le_mul_of_nonneg_left (ih fun k hk => h k (Nat.lt_succ_of_lt hk))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem packet_bound (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 1 ≤ B) (X : Test i) (n : ℕ)
    (h : ∀ k ≤ n, Height.Effective e ν A C b B (B^k*i) (F (B^k*i)) (G (B^k*i))) :
    prediction (packet e F G (ν := ν) hB X n).val (B^n*i) ≤
      (1+2*(2*C+1)*A) * ((B:ℝ)^(-b))^n * prediction X.val i := by
  rw [mul_assoc]
  exact ((h n le_rfl).last _).trans (mul_le_mul_of_nonneg_left
    (advance_bound e F G hB X n fun k hk => h k hk.le) (by positivity))

theorem packet_price {q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hq : (B:ℝ)^(-b) ≤ q) (X : Test i) (n : ℕ)
    (h : ∀ k ≤ n, Height.Effective e ν A C b B (B^k*i) (F (B^k*i)) (G (B^k*i))) :
    prediction (packet e F G (ν := ν) hB X n).val (B^n*i) ≤
      ((1+2*(2*C+1)*A) / q) * q^(n+1) * prediction X.val i := by
  have hq' : 0 < q := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hB) _).trans_le hq
  rw [pow_succ',← mul_assoc _ q,div_mul_cancel₀ _ hq'.ne']
  refine (packet_bound e F G hA hC hB X n h).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hq _) (by positivity))
    (prediction_nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
